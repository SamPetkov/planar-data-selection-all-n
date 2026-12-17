# Verification on 17 December 2026

Lean 4.31.0 elaborated the 7 proof modules in `PlanarDataSelection/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`PlanarDataSelection.lean`](PlanarDataSelection.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 22 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
ae4debeb9009f3579c8af1862c32bfd31f57643d4a238e4c5421278ca3b88484  CheckAxioms.lean
018adec6b7104fd501667bcad9708e93f1bbd9be9316bb0f86e6cb38fab77724  PlanarDataSelection.lean
bb0045edf148143888d4e0b83a8f4fbcbb9417b52a17930265146dbe07aab6eb  PlanarDataSelection/Basic.lean
de694a09e223eccf80b508d0123a71dd6bc91145183d627a8914d7e419542232  PlanarDataSelection/Certificates.lean
5e9fd218f0e4d368837e49f78137be526e7cf6b55f5e15510efa7c693885fb73  PlanarDataSelection/ExactCertificates.lean
eb0dde86deadc982210eeedcdb030dc4bf2ceefaf73de07e3d8241bcba3b8476  PlanarDataSelection/Extremal.lean
f46f4b605720d65a1ba2aa85e56396bb3c76878ef799003f0524e679efa42e8e  PlanarDataSelection/Main.lean
52d3b738aa636e5d311ee3014ab8238d37fb20a9be64f0fd05c44c1248f32b71  PlanarDataSelection/SupportReduction.lean
6b37be20744549217e1814d8a460ebe637356b4e3d63a868f311ffa22edd5d8e  PlanarDataSelection/TriangleCertificate.lean
be97127d2888812b77402bf07bc663d12c8bd1742a73c66df1c6934f73ab643e  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
