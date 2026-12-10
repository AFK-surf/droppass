"""Generate the provider evidence matrix with the same RGBA mask as Invar diff."""
import argparse
import json
from pathlib import Path

from PIL import Image, ImageChops

SEPARATOR = (48, 52, 64, 255)


def diff(before, after):
    if before.size != after.size:
        raise ValueError(f"Image sizes differ: {before.size}, {after.size}")
    channels = ImageChops.difference(before, after).split()
    strongest = channels[0]
    for channel in channels[1:]:
        strongest = ImageChops.lighter(strongest, channel)
    mask = strongest.point([0] + [255] * 255)
    old_rgb = before.split()[:3]
    heatmap = Image.merge("RGB", tuple(c.point([x // 3 for x in range(256)]) for c in old_rgb))
    red = Image.new("L", before.size, 255)
    green = Image.new("L", before.size, 24)
    blue = strongest.point([160 + x * 95 // 255 for x in range(256)])
    hot = Image.merge("RGB", (red, green, blue))
    heatmap.paste(hot, mask=mask)
    width, height = before.size
    changed = width * height - strongest.histogram()[0]
    difference = sum(sum(pixel * count for pixel, count in enumerate(channel.histogram())) for channel in channels)
    return heatmap, {
        "pixels": width * height,
        "changed_pixels": changed,
        "changed_percent": round(100 * changed / (width * height), 4),
        "mae": round(difference / (width * height * 4), 4),
    }


def triptych(before, after, heatmap):
    width, height = before.size
    out = Image.new("RGBA", (3 * width + 8, height), SEPARATOR)
    for index, image in enumerate((before, after, heatmap)):
        out.paste(image, (index * (width + 4), 0))
    return out


def load_pair(before, after):
    with Image.open(before) as old, Image.open(after) as new:
        return old.convert("RGBA"), new.convert("RGBA")


def collect_pairs(dirs):
    for old_dir, new_dir in dirs:
        legacy = {p.name: p for p in Path(old_dir).glob("*.png")}
        native = {p.name: p for p in Path(new_dir).glob("*.png")}
        if legacy.keys() != native.keys():
            raise ValueError(f"Missing native: {legacy.keys() - native.keys()}; missing legacy: {native.keys() - legacy.keys()}")
        for name in sorted(legacy):
            yield name, legacy[name], native[name]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pair", nargs=2, action="append", metavar=("LEGACY", "NATIVE"), required=True)
    parser.add_argument("--check-invar", type=Path, help="One existing Invar triptych for pixel equality")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    results = {}
    sheets = {}
    checked = False
    for name, old_file, new_file in collect_pairs(args.pair):
        old, new = load_pair(old_file, new_file)
        heatmap, stats = diff(old, new)
        results[name] = stats
        if args.check_invar and name == args.check_invar.name:
            with Image.open(args.check_invar) as expected:
                actual = triptych(old, new, heatmap)
                if ImageChops.difference(actual, expected.convert("RGBA")).getbbox(alpha_only=False):
                    raise ValueError("The triptych does not match Invar diff")
            checked = True
        if name.startswith("light-auth-"):
            kind, method = name.removeprefix("light-auth-").removesuffix(".png").split("-", 1)
            sheets.setdefault(method, {})[kind] = (old_file, new_file)
    if args.check_invar and not checked:
        raise ValueError("No comparison matched the Invar verification image")
    for method, states in sorted(sheets.items()):
        rows = []
        for kind in ("method", "list", "detail"):
            if kind not in states:
                continue
            before, after = load_pair(*states[kind])
            heatmap, _ = diff(before, after)
            rows.append(triptych(before.reduce(2), after.reduce(2), heatmap.reduce(2)))
        width = max(row.width for row in rows)
        height = sum(row.height for row in rows) + 4 * (len(rows) - 1)
        sheet = Image.new("RGBA", (width, height), SEPARATOR)
        offset = 0
        for row in rows:
            sheet.paste(row, (0, offset))
            offset += row.height + 4
        sheet.save(args.output / (method + ".png"), compress_level=4)
    (args.output / "comparisons.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"{len(results)} comparisons across {len(sheets)} methods")


if __name__ == "__main__":
    main()
