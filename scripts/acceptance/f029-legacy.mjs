import { chromium } from "../old/web/node_modules/playwright/index.mjs";
import assert from "node:assert/strict";
const origin = process.argv[2];
const browser = await chromium.launch({ executablePath: process.env.BASELINE_CHROMIUM });
try {
  for (const theme of ["light", "dark"]) {
    for (const [layout, width, height] of [["wide", 1280, 900], ["compact", 390, 844]]) {
      const context = await browser.newContext({ colorScheme: theme, viewport: { width, height }, deviceScaleFactor: 2 });
      await context.route("**/*", route => new URL(route.request().url()).origin === origin ? route.continue() : route.abort());
      await context.route("**/src/web-api/createWebApi.ts*", async route => {
        const response = await route.fetch();
        const original = await response.text();
        const start = original.indexOf("if (new URLSearchParams(location.search).get(\"fixture-agents\")");
        const end = original.indexOf("await migrationReady;", start);
        assert.ok(start >= 0 && end > start);
        const body = original.slice(0, start) + `
          if (new URLSearchParams(location.search).get("fixture-expiry") === "1") {
            const fixture = getActiveRuntime();
            if (!fixture) return [];
            await fixture.ready;
            const item = (await fixture.vault.listSecrets()).find(item => item.name === "Example workspace");
            if (!item) return [];
            const now = Date.now();
            return [[null, 691200000, true], [null, 259200000, false], [now - 60000, 7200000, false], [now + 1860500, 300000, false]].map(([expiresAt, elapsed, remote], i) => ({
              id: "fixture-" + i, requesterId: remote ? "fixture-remote" : "fixture-agent", requesterName: remote ? "Remote Fixture" : "Fixture Agent",
              requesterDescription: "", requesterExecutable: null, requesterSource: remote ? "remote" : "local",
              deviceName: remote ? "Cloud relay" : "Example Mac", authMethodId: null, authMethodName: null,
              secretId: item.id, secretName: item.name, scopeType: "metadata",
              reason: "", fieldKeys: [], expiresAt, createdAt: now, updatedAt: now, lastUsedAt: now - elapsed,
            }));
          }
        ` + original.slice(end);
        await route.fulfill({ response, body });
      });
      const page = await context.newPage();
      const button = name => page.getByRole("button", { name, exact: true });
      const password = page.getByPlaceholder("Master password");
      await page.goto(origin);
      await password.fill("ExampleFixturePassword");
      await button("Create Vault").click();
      await button("New Item").click();
      await page.locator(".service-card-name").getByText("Custom", { exact: true }).click();
      await page.getByPlaceholder("Item name").fill("Example workspace");
      await button("add another field").click();
      await button("Password").click();
      await page.getByPlaceholder("Enter password").fill("example-only");
      await button("Save").click();
      await page.getByRole("heading", { name: "Example workspace", exact: true }).waitFor();
      await page.goto(origin + "/?fixture-expiry=1");
      await password.fill("ExampleFixturePassword");
      await button("Unlock with Password").click();
      await page.getByText("Example workspace", { exact: true }).first().click();
      const section = page.locator(".item-detail-authorization-list");
      await section.waitFor();
      assert.deepEqual(await section.locator(".item-detail-authorization-expiry").allTextContents(),
        ["ask again in 31 min", "ask again now", "never re-ask", "never re-ask"]);
      assert.deepEqual(await section.locator(".item-detail-authorization-source").allTextContents(), ["Local", "Local", "Local", "Remote"]);
      const day = new Date(Date.now() - 691200000).toLocaleDateString("en-US", {month:"short", day:"numeric"});
      assert.deepEqual(await section.locator(".item-detail-authorization-activity").allTextContents(), ["used 5 min ago", "used 2h ago", "used 3d ago", "used " + day]);
      await page.mouse.move(width - 1, height - 1);
      await page.screenshot({ path: `f029-evidence/source-old-${theme}-${layout}.png`, animations: "disabled" });
      console.log(theme, layout, "sorted source, activity, and expiry labels");
      await context.close();
    }
  }
} finally {
  await browser.close();
}
