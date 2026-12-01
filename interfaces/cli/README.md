# cli: `ot` (short for opentheory)

```bash
interfaces/cli/ot certify heldout ../open-theory-methods/examples/certified_accuracy/model/pacbayes_digits64.json --out /tmp/cert
interfaces/cli/ot verify /tmp/cert            # exit 0 accept, 1 reject, 2 error
interfaces/cli/ot verify /tmp/cert --json     # machine-readable report
```

`ot certify` loads the untrusted producers from a checkout of
[open-theory-methods](https://github.com/open-theory-org/open-theory-methods) (`../open-theory-methods`, or
`$OPENTHEORY_METHODS`). `ot verify` never loads them.

Run it from an OpenTheory checkout after `lake build`. To call it as `ot`, add `interfaces/cli` to your `PATH`.
