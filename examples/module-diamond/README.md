# Module graph example

Build the graph checker with the pinned Lean toolchain and run the regression.

```sh
make
python3 test_module_graph.py
```

The regression compiles the four sources here into real Lean module files.
`Diamond.Join` imports both `Diamond.Left` and `Diamond.Right`, which
each import `Diamond.Base`. After an edit to the left branch, the worker
checks that branch and the join again. It reuses the base and the right
branch's kernel checks. It also tests changes to the base, a removed
import, and missing or corrupted private module parts.

For an existing compiled diamond, the public client takes its root and search directory.

```sh
./window-cache graph Diamond.Join --search-path /path/to/compiled/modules
./window-cache graph Diamond.Join --search-path /path/to/compiled/modules --full-refresh
./window-cache stop
```

The underlying worker exposes `.lake/build/bin/window-graph --worker` with
one JSON object per input line. Supply the absolute directories containing
the `.olean` trees, the root module, and the check mode.

```json
{"searchPath":["/absolute/build/lib/lean"],"root":"Diamond.Join","mode":"auto"}
```

Each successful reply lists the modules whose kernel checks ran and those
whose kernel checks were reused. The worker validates the current graph
and reads every module's current checking inputs on each request. Set
`mode` to `full` to recheck every module. Keep the process open for
multiple requests. Closing its input releases the in-memory cache and
private file copies.

Set `TMPDIR` to a private location with enough disk space for the module
files. On success, the worker packs retained bytes into a single
unlinked file. The operating system releases it when the worker exits.
The named staging files are removed after each request. To cap the total
source bytes accepted per snapshot, set `WINDOW_GRAPH_SNAPSHOT_BYTES`.
This optional disk cap is independent of the in-memory kernel cache limit.
