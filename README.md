# World-Record Upper Bound and First Lean 4 Formalization for the $K_7$ Ramsey Multiplicity Constant $c_7$ (`C89d`)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

This repository contains a **new all-time world-record upper bound** and the **first complete, end-to-end, pure-kernel Lean 4 (`v4.31.0`) + Mathlib formalization** for the $K_7$ Ramsey multiplicity constant (Optimization Problems Constant `C89d`):

$$
c_7 := \lim_{n \to \infty} \frac{\min_{|V(G)| = n} \bigl(k_7(G) + k_7(\overline{G})\bigr)}{\binom{n}{7}} \;\le\; \frac{682530529}{10^9} \cdot 2^{-20} \;=\; 0.682530529 \cdot 2^{-20}.
$$

Our unified 2048-block boundary graphon $W_{2048}^{\mathrm{bd}}(q, r)$ achieves the exact rational certificate at $(q, r) = (55/146,\, 377/436)$:

$$
\Phi_7\!\left(W_{2048}^{\mathrm{bd}}\!\left(\tfrac{55}{146}, \tfrac{377}{436}\right)\right)
= \frac{51905583129709409365632866412693292202731711833207129650509444029601}{79742878139736161155235130840362206339188136082742403971846541325394509824}
= 0.682530528186404\ldots \cdot 2^{-20},
$$

strictly improving the previous record of Ahmet Demirbas (`0.682544652839519... * 2^{-20}`, 29 November 2026) by $+1.4124653 \times 10^{-5} \cdot 2^{-20}$, and providing the **first machine-checked Lean 4 proof** of any nontrivial upper bound on $c_7$ (`0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## Historical Progression of Upper Bounds on $c_7$ (`C89d`)

| Upper Bound (multiple of $2^{-20}$) | Reference | Construction | Formalized in Lean 4? |
| :--- | :--- | :--- | :--- |
| $1.000000 \cdot 2^{-20}$ | Erdős (1962) | Uniform random $2$-colouring | — |
| $0.835 \cdot 2^{-20}$ | Jagger–Šťovíček–Thomason (1996) | General upper bound for $t \ge 7$ | No |
| $0.715527013006\ldots \cdot 2^{-20}$ | Referee of Franek (2002) | $\mathbb{Z}_2^{10}$ Cayley graph ($786730270789 \cdot 2^{-60}$) | No |
| $0.686897717202\ldots \cdot 2^{-20}$ | Deza–Franek–Liu (2012) | $\mathbb{Z}_2^{11}$ Cayley graph ($48336129738037 \cdot 2^{-66}$) | No |
| $0.686659739973\ldots \cdot 2^{-20}$ | Demirbas (2026) | $\mathbb{Z}_3 \times \mathbb{Z}_2^{10}$ Cayley graph | No |
| $0.682544652839519\ldots \cdot 2^{-20}$ | Demirbas (29 Nov 2026) | 1024-block $\mathrm{VO}^-(10,2)+F+W$ step graphon | No |
| **$0.682530556541923\ldots \cdot 2^{-20}$** | **This work (dyadic)** | **2048-block $W_{2048}^{\mathrm{bd}}(193/512,\, 443/512)$** | **Yes (`ramsey_k7_dyadic_record`)** |
| **$0.682530528186404\ldots \cdot 2^{-20}$** | **This work (headline)** | **2048-block $W_{2048}^{\mathrm{bd}}(55/146,\, 377/436)$** | **Yes (`ramsey_k7_world_record`)** |

---

## Mathematical Construction

Starting from the elliptic quadratic form $Q_{10}(z) = z_0 z_1 \oplus z_2 z_3 \oplus z_4 z_5 \oplus z_6 z_7 \oplus (z_8 \lor z_9)$ on $\mathbb{F}_2^{10}$, the 32-element support $F \subset Q_{10}^{-1}(1)$, and the 7-element totally singular 3-space $W \subset Q_{10}^{-1}(0) \setminus \{0\}$ (with $F \oplus W = F$), we split every block $x \in \mathbb{F}_2^{10}$ into two equal-weight layers $(a, x) \in \mathbb{F}_2 \times \mathbb{F}_2^{10}$ ($2048$ blocks total):

- **$\beta_{K_3}$-twisted $F$-boundary:** On pairs with $x \oplus y \in F$ (which always cross the bipartition $\mathrm{part}_{10}(z) = z_0 \oplus z_1 \oplus z_8$), the directed bilinear form $\beta_{K_3}(x, y)$ selects one of the two layer parities to carry weight $q \in [0, 1]$ and sets the other to $0$, preserving full vertex-transitivity and edge-orbit transitivity while slashing $K_7$ collisions.
- **Anti-diagonal $W$-softening:** On pairs with $x \oplus y \in W$, same-layer pairs stay weight $1$ while cross-layer pairs take weight $r \in [0, 1]$.
- **Exact 62-term polynomial:** For all $(q, r) \in [0, 1]^2$, $\Phi_7(W_{2048}^{\mathrm{bd}}(q, r)) = (P_{\mathrm{red}}(q, r) + P_{\mathrm{blue}}(1 - q, 1 - r)) / 2048^6$ is a 62-term bivariate polynomial (39 Red + 23 Blue terms, $\max a = 12$, $\max b = 12$).

---

## Formalization Architecture (Pure Lean 4 Kernel, Zero `native_decide`)

| Module | Role |
| :--- | :--- |
| `RamseyK7/Defs.lean` | `cliqueCount`, `monoDensity`, `IsRamseyMultUpperBound`, `limit_le_of_isRamseyMultUpperBound` |
| `RamseyK7/FirstMoment.lean` | Measure-free finite product-Bernoulli first-moment theorem `graphon_isRamseyMultUpperBound` |
| `RamseyK7/KernelCore.lean` | Zero-Mathlib pure-kernel engine: strict `bindNat`, 1024/2048-bit SWAR popcounts, packed-GMP adjacency tables, raw-`Nat` flattened-word orbit verifiers, 56-bit Kronecker-shifted Level-4 leaf evaluators |
| `RamseyK7/BitMask1024.lean` & `BitMask2048.lean` | Complete correctness proofs of `pop1024`, `pop2048`, `lane_of_sum`, and byte-unrolled `extractMask2048N` |
| `RamseyK7/VO10Geom2048.lean` | Algebraic geometry of $\mathrm{VO}^-(10,2)+F+W$, $W_{2048}^{\mathrm{bd}}$, and `testBit` bridges for all 10 adjacency masks |
| `RamseyK7/Aut2048.lean` | Verified `IsAut2048` / `IsAutRedW` automorphisms (`transL`, `flipBit`, `permLR`, `baseAut2048`, `redWAut2048`, `flipCoset`) and raw-`Nat` orbit-tree soundness |
| `RamseyK7/LeafEval.lean` | Soundness of 56-bit Kronecker packing, `evalLeafVertexMode`, `evalLeafMode`, Level-4 `evalLeafL4Mode`, `evalL2ChunkL4`, and `evalO10TreeN` |
| `RamseyK7/Cert*.lean` (63 modules) | Pure-kernel `rfl` certificates: `CertO10`, `CertBlueW1279`, `CertBlueW1039`, `CertBlueF`, `CertRedF`, `CertRedW` (57 Level-4 orbit-reduced chunks + 6 headers) |
| `RamseyK7/CertBridge.lean` & `Bridge.lean` | Stitches all 63 certificates via vertex/edge-orbit transitivity, 21-pair double-counting, and 64-to-1 layer projection to prove `monoPhi 7 (W2048_bd q r) = Phi7_2048 q r` |
| `RamseyK7/Main.lean` | Headline theorems: `ramsey_k7_unified_poly`, `ramsey_k7_world_record_exact`, `ramsey_k7_world_record`, `ramsey_k7_dyadic_record` |
| `verify_c7_record.py` | Independent zero-dependency exact-rational Python 3 verifier (~19 seconds) |

---

## Verification Instructions

```bash
# 1. Build the entire Lean 4 + Mathlib formalization from scratch (0 sorry, 0 native_decide)
lake exe cache get
lake build RamseyK7

# 2. Verify exact axioms of all headline theorems
lake env lean CheckAxioms.lean

# 3. Run the independent exact-arithmetic Python verifier
python3 verify_c7_record.py
```

---

## License

Released under the [MIT License](LICENSE).
