# Moving to a new version of Lean

How the project follows Lean upstream. It has only ever run on `v4.37.0-rc1`, so how much work a bump
is has not been measured yet: the first one will tell, and this page should be updated with what it
shows.

## The policy

- Lean publishes a release every month: a release candidate first, then the final version about a
  month later. Mathlib moves to each one, release candidates included, within days. `main` follows
  the latest Lean the same way.
- Each release of this project works with exactly one version of Lean, which its name says:
  `lean-machine-VERSION-lean-LEAN-linux-ARCH.tar.zst`. There are no branches for older versions of
  Lean unless someone needs one: the machine depends on Lean's internals too closely for one branch
  to support several.
- The rule of the design stays: the machine adapts to unmodified Lean and Mathlib. Proposals upstream
  that would make the machine's work easier, such as the caches whose results depend on reference counts
  (see "Limits" in the README), are welcome but optional: a bump must never wait for one.

## What depends on the version of Lean

| What | Where | How a change shows |
|---|---|---|
| The toolchain | `lean-toolchain` | |
| Lean's compiler and its data: IR declarations, `ModuleSetup`, the compiler's API | `FromIR.lean`, `AsLean.lean`, `Compile.lean`, `ToRust.lean` | `lake build` fails |
| Functions that Lean implements natively (`@[extern]`) | `rust/src/prim.rs`, `LeanMachine/Links.lean`, `LeanMachine/Files.lean` | The machine stops at the first call of one it does not know, which may only come deep in a Mathlib build |
| The format of `.olean` files: the version byte, the header, the kinds of objects | `rust/src/olean.rs`, `LeanMachine/Files.lean` | Files are refused when they are loaded |
| The version and git hash in the header of the `.olean` files the machine writes | `LeanMachine/Files.lean`, `leanVersion` and `githash` | Nothing: the files would say they come from the old version. These should come from `Lean.versionString` and `Lean.githash` |
| Lake's arguments to `lean`, and the setup it passes | `AsLean.Request.parse`, `Compile.Header.parse` | Refused: options the machine does not know are errors |
| The files Lean writes with a module | `OLEAN_PARTS` in `rust/src/lib.rs` | The comparison with Lean fails |
| Which files the elaborator reads, and how | `LeanMachine/Files.lean`, the requests to the host | A new kind of access is refused or stops the machine |
| The kernel | `Lean4Lean/`, a copy of Lean4Lean with changes of its own (see `Lean4Lean/README.md`) | `lake build` fails, or declarations are rejected |
| Which modules are Lean's own, translated rather than interpreted | `isLean` in `AsLean.lean` and `Main.lean` | New top-level libraries in the toolchain are interpreted, which is slower but still right |
| Mathlib, for the largest comparison | a checkout of the matching version | |

## The steps of a bump

On a branch, with a pull request, so that `.github/workflows/release.yml` runs on it. The steps go
from the cheapest to the most expensive, and each one finds what the next would find later and more
slowly.

1. **Bump.** Change `lean-toolchain`. Take Lean4Lean at the commit that matches the new version, and
   carry over the changes that `Lean4Lean/README.md` lists; update the commit it names.
2. **`lake build`.** Fix what no longer compiles: the IR, the compiler's API, the setup. Its checks
   (`LeanMachine/Test.lean`, `HostTest.lean` and the others) run with it.
3. **Natively implemented functions.** Compare the functions that the new toolchain's `Init`, `Std`
   and `Lean` implement natively with those the machine implements, and implement what is new. This
   is not automated yet; see below.
4. **`tests/run.sh`.** Compiles files on the machine and compares them with Lean byte for byte,
   which finds what changed in what primitives compute.
5. **`tests/compiler.sh`.** Translates the new compiler to Rust and builds it, then compares it with
   the machine and has Lake build `tests/project` with it. The translation is mechanical, but the
   build is a long one.
6. **Mathlib.** Build the matching Mathlib with the machine, check every module's export with
   `scripts/check-build.sh`, and compare with plain Lean with `scripts/compare-build.sh`. This is the
   real test of a bump. It needs about 18 GB of memory with 4 jobs, more than GitHub's free runners
   have, so it runs on a larger machine, before a tag.
7. **Record what is known to differ.** Differences from Lean that remain must be understood and
   written under "Limits" in the README, as the renumbering is.
8. **Release.** Merge, and tag `vX.Y.Z`; the workflow publishes the release.

## What would make bumps cheaper

Not done yet, in the order they would pay off:

- **A check of natively implemented functions**, run by `lake build` or `tests/run.sh`: list every
  `@[extern]` and `@[implemented_by]` in the toolchain's `Init`, `Std` and `Lean`, compare with what
  the machine implements, and fail on any it does not know. It would find in seconds what otherwise
  shows only when some Mathlib tactic happens to call the function.
- **The version and git hash from Lean**, instead of written in `Files.lean`.
- **A scheduled workflow** that watches Lean's releases and opens a pull request with the new
  `lean-toolchain`, as Mathlib's does: its first run says how much the new version breaks.
