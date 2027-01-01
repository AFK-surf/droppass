  const vaultRoute = "/v1/vaults/" + created.id;
  const pullPath = vaultRoute + "/pull";
  let releasePull;
  transport.held.set(pullPath, new Promise(resolve => { releasePull = resolve }));
  try {
    await activate(first, "Sync Now");
    const syncing = control(first, "Syncing…");
    await syncing.waitFor({state: "attached", timeout: 15000});
    assert.equal(await syncing.evaluate(el => el.disabled || el.getAttribute("aria-disabled") === "true"), true);
    transport.blocked.add(pullPath);
  } finally {
    releasePull();
    transport.held.delete(pullPath);
  }
  await control(first, "Retry Sync").waitFor({state: "attached", timeout: 15000});
  transport.blocked.delete(pullPath);
  await activate(first, "Retry Sync");
  await control(first, "Sync Now").waitFor({state: "attached", timeout: 15000});
  console.log("F018: Sync Now → disabled Syncing → Retry Sync → Sync Now");

  const ids = [];
  for (const name of ["Packaged grant one", "Packaged grant two"]) {
    const result = await rpc(first, "save", {draft:{
      name,
      fields: [
        {key:"username", label:"Username", kind:"text", value:"lin@example.com"},
        {key:"password", label:"Password", kind:"password", value:"fixture-secret-never-print"},
      ],
    }});
    ids.push(result.items.find(item => item.name === name).id);
  }
  const cliCall = promisify(execFile);
  const env = { ...process.env, DROPPASS_DATA_DIR: cliRoot };
  const { agent_code: issuedCode } = await rpc(first, "agent-code");
  assert.ok(issuedCode?.code, "expected registration code from web worker");
  await cliCall(cli, ["connect", created.id, "--backend", origin, "--code", issuedCode.code, "--agent-name", "Grant Fixture CLI"], {env});
  const status = JSON.parse((await cliCall(cli, ["status", "--json"], {env})).stdout);
  assert.deepEqual(status, {connected:true, mode:"remote", backend_url:origin, vault_id:created.id});
  console.log("F079: packaged Linux CLI returned the exact configured remote status");
  async function approveMetadata(id) {
    const count = await first.evaluate(() => window.fixtureEvents.filter(entry => entry.event === "prompt").length);
    const pending = cliCall(cli, ["get", "--id", id, "--json"], {env, timeout:40000});
    pending.catch(() => {});
    await first.waitForFunction(expected => window.fixtureEvents.filter(entry => entry.event === "prompt").length > expected,
      count, {timeout:20000});
    await first.bringToFront();
    await activate(first, "Allow");
    const {stdout} = await pending;
    const result = JSON.parse(stdout);
    assert.equal(result.status, "ok");
    assert.equal(result.secret.id, id);
    assert.equal(result.secret.fields.find(field => field.key === "username").value, "lin@example.com");
    const sensitive = result.secret.fields.find(field => field.key === "password");
    assert.ok(sensitive.blob_id);
    assert.equal(Object.hasOwn(sensitive, "value"), false);
    assert.equal(stdout.includes("fixture-secret-never-print"), false);
  }
  for (const id of ids) await approveMetadata(id);
  console.log("F082: two metadata-only approvals returned descriptors with no credential value");

  await activate(first, "Agents");
  const single = first.locator('#a11y [aria-label="Delete authorization"]');
  await first.waitForFunction(() => document.querySelectorAll('#a11y [aria-label="Delete authorization"]').length === 2, null, {timeout:15000});
  assert.equal(await first.locator('#a11y [aria-label="Remove Agent Access"]').count(), 1);
  const before = (await rpc(first, "grant-list")).authorizations;
  assert.equal(before.length, 2);
  await single.first().evaluate(el => el.click());
  await first.waitForFunction(() => document.querySelectorAll('#a11y [aria-label="Delete authorization"]').length === 1, null, {timeout:15000});
  const remaining = (await rpc(first, "grant-list")).authorizations;
  assert.equal(remaining.length, 1);
  assert.ok(before.some(grant => grant.id === remaining[0].id));
  assert.equal(await first.locator('#a11y [aria-label="Remove Agent Access"]').count(), 1);
  console.log("F075: one agent grouped two grants; deleting one row preserved the other grant");

  await activate(first, "Change expiry");
  await activate(first, "Expire now");
  const old = (await rpc(first, "grant-list")).authorizations.find(grant => grant.id === remaining[0].id);
  if (old) assert.ok(old.expires_at <= Math.floor(Date.now()/1000), old.expires_at);
  await approveMetadata(remaining[0].item);
  console.log("F029 Agents: options Expire now made the packaged CLI request reapproval");

  const absent = "f".repeat(32);
  const missing = await cliCall(cli, ["get", "--id", absent, "--json"], {env, timeout:12000}).then(
    result => ({code:0, stdout:result.stdout}),
    error => ({code:error.code, stdout:error.stdout}),
  );
  assert.equal(missing.code, 2);
  assert.equal(missing.stdout.trim(), "");
  console.log("F085: unknown item returned exit 2 with an empty stdout");
