# Provider authentication comparisons

The 31 sheets below use the same synthetic entries. Each sheet shows the wide, light-mode setup, list, and detail states in that order. Each row shows legacy, native, and the pixel difference. [Comparisons](comparisons.json) records all 372 wide, compact, light, and dark pairs measured at their source resolution.

The legacy baseline uses `AFK-surf/droppass-old` at `d635d7eb2a5043aa4bfce5f79ad27326cfd806b0` with a synthetic desktop capabilities and provider adapter. Native shots use the production Invar views. The Farview sheet uses the old BrowserChrome component and the native capture window over the same local fixture page.

[Farview capture window](farview-browser.png)

The wide dialogs and compact sheets share the legacy width and height caps. A dialog is centered on its content, so different line wraps in the two renderers can move its top edge even with the same center and width. Timestamp text can also differ because the two fixtures record their clocks independently.

## Services

- OpenAI · [Codex OAuth](openai-codex-oauth.png)
- OpenAI · [OpenAI Credentials](openai-api-key.png)
- OpenAI · [OpenAI Browser Login](openai-cookie.png)
- Anthropic · [Anthropic Credentials](anthropic-api-key.png)
- Anthropic · [Anthropic Browser Login](anthropic-cookie.png)
- Linear · [Linear Credentials](linear-api-key.png)
- Linear · [Linear Browser Login](linear-cookie.png)
- Notion · [Notion Credentials](notion-integration-token.png)
- Notion · [Notion Browser Login](notion-cookie.png)
- Vercel · [Vercel Credentials](vercel-api-token.png)
- Vercel · [Vercel Browser Login](vercel-cookie.png)
- Sentry · [Sentry Credentials](sentry-auth-token.png)
- Sentry · [Sentry Browser Login](sentry-cookie.png)
- GitHub · [GitHub Access](github-pat.png)
- GitHub · [GitHub Browser Login](github-cookie.png)
- Slack · [Slack Access](slack-bot-token.png)
- Slack · [Slack Browser Login](slack-cookie.png)
- Google Calendar · [OAuth Client Credentials](google-calendar-oauth-client.png)
- Google Calendar · [Google Browser Login](google-calendar-cookie.png)
- AWS · [Access Keys](aws-access-keys.png)
- AWS · [AWS Browser Login](aws-cookie.png)
- 小红书 · [Cookie Login](xiaohongshu-cookie.png)
- X · [Cookie Login](x-cookie.png)
- Bilibili · [Cookie Login](bilibili-cookie.png)
- Instagram · [Cookie Login](instagram-cookie.png)
- 微博 · [Cookie Login](weibo-cookie.png)
- TikTok · [Cookie Login](tiktok-cookie.png)
- 抖音 · [Cookie Login](douyin-cookie.png)
- Website · [Website Secret](website-manual.png)
- Website · [Browser Login](website-cookie.png)
- Custom · [Custom Secret](generic-manual.png)

## Reproduce

From the rewrite checkout, render the 31 method views in each state by passing `auth-method-`, `auth-list-`, and `auth-detail-` in turn as `DROPPASS_SHOT_PREFIX` to `invar shot --pkg apps/vault/shots --out <output> --scale 2`.

The legacy capture scripts take a workspace containing `old/web` with its dependencies, an output directory, and the path to an installed Chromium headless shell. Run `scripts/capture-legacy-auth-methods.mjs` for the setup states and `scripts/capture-legacy-auth-details.mjs` for the list and detail states. The provider fixture serves responses locally and the browser allows network requests only to the local fixture. Combine both legacy screenshot directories, then run `python3 scripts/provider-shot-comparison.py <output> --pair <legacy> <native>` with Pillow installed. Its RGBA masking matches `invar diff --sbs`.

Codex callback, exchange, token rotation, and usage run against a loopback issuer. Provider checks for OpenAI, Anthropic, Linear, Notion, Vercel, Sentry, and GitHub run against a local HTTP fixture. The native Farview capture uses a synthetic site with a cookie and localStorage. These fixtures use no real provider credentials.
