-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions for Non-Periodicity, Wan Volume Degrees, and Modular Period Transcendence

Shared mathematical definitions, concrete algebraic groups, Peter–Weyl weights,
explicit compact semialgebraic volume regions, and transparent hypothesis bundles
separating unconditional algebraic/analytic theorems from explicitly named derived
local geometric inputs and cited prior theorems.

Zero custom axioms appear anywhere in the repository; all proofs check strictly
against Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

/-! ## 1. Basic Constants and Matrix Types -/

/-- `t = 2 π i ∈ ℂ`, the fundamental Tate period. -/
noncomputable def tPi : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- `2 × 2` matrices over a ring `K`. -/
abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- General linear group `GL₂(K)`. -/
abbrev GL2 (K : Type*) [CommRing K] := Matrix.GeneralLinearGroup (Fin 2) K

/-! ## 2. The Connected Reductive Modular Group `H` and Its Derived Subgroup -/

/-- The ambient product `Kˣ × ∏_{i : Fin r} GL₂(K)` carrying the Tate coordinate `s`
and `r` modular rank-2 blocks `B₁, …, B_r`. -/
abbrev AmbientGroup (K : Type*) [CommRing K] (r : ℕ) :=
  Kˣ × (Fin r → GL2 K)

/-- The connected reductive algebraic group
`H = { (s, B₁, …, B_r) ∈ 𝔾_m × ∏ GL₂ : det B_i = s^{d_i} }` over `K`. -/
def ModularGroupH (K : Type*) [CommRing K] {r : ℕ} (d : Fin r → ℕ) :
    Subgroup (AmbientGroup K r) where
  carrier := { p | ∀ i : Fin r, Matrix.GeneralLinearGroup.det (p.2 i) = p.1 ^ (d i) }
  one_mem' := by
    intro i
    simp
  mul_mem' := by
    intro a b ha hb i
    simp [map_mul, ha i, hb i, mul_pow]
  inv_mem' := by
    intro a ha i
    simp [map_inv, ha i, inv_pow]

/-- The simply connected derived subgroup `∏_{i : Fin r} SL₂(K)` embedded in
`AmbientGroup K r` at `s = 1`. -/
def SL2Prod (K : Type*) [CommRing K] (r : ℕ) :
    Subgroup (AmbientGroup K r) where
  carrier := { p | p.1 = 1 ∧ ∀ i : Fin r, Matrix.GeneralLinearGroup.det (p.2 i) = 1 }
  one_mem' := by
    refine ⟨rfl, fun i => ?_⟩
    simp
  mul_mem' := by
    intro a b ha hb
    refine ⟨by simp [ha.1, hb.1], fun i => ?_⟩
    simp [map_mul, ha.2 i, hb.2 i]
  inv_mem' := by
    intro a ha
    refine ⟨by simp [ha.1], fun i => ?_⟩
    simp [map_inv, ha.2 i]

/-- The Tate character projection `s : H →* Kˣ`. -/
def sProj (K : Type*) [CommRing K] {r : ℕ} (d : Fin r → ℕ) :
    ModularGroupH K d →* Kˣ where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exact algebraic dimension of `H` computed from its exact sequence
`1 → ∏_{i=1}^r SL₂ → H → 𝔾_m → 1`: `dim(𝔾_m) + ∑_{i : Fin r} dim(SL₂) = 1 + 3r`. -/
def modularGroupDim (r : ℕ) : ℕ :=
  1 + ∑ _i : Fin r, 3

/-! ## 3. Peter–Weyl Irreducible Weights and Adjoint Weights -/

/-- Label `(b, a₁, …, a_r) ∈ ℤ × ℕ^r` of the irreducible algebraic `H`-representation
`W_{b, a} = s^b ⊗ ⨂_i Sym^{a_i}(B_i)`. -/
structure PWWeight (r : ℕ) where
  b : ℤ
  a : Fin r → ℕ
  deriving DecidableEq

/-- The maximum Hodge–Tate / Sen weight `D(b, a) = b + ∑_i a_i d_i` of `W_{b, a}`. -/
def DWeight {r : ℕ} (d : Fin r → ℕ) (w : PWWeight r) : ℤ :=
  w.b + ∑ i : Fin r, (w.a i : ℤ) * (d i : ℤ)

/-- The set of all `μ`-weights occurring in `W_{b, a} = s^b ⊗ ⨂_i Sym^{a_i}(B_i)`,
where `s` has weight `1` and `B_i` has weights `{0, d_i}`. -/
def IrrepWeights {r : ℕ} (d : Fin r → ℕ) (w : PWWeight r) : Set ℤ :=
  { m | ∃ c : Fin r → ℕ, (∀ i, c i ≤ w.a i) ∧ m = w.b + ∑ i : Fin r, (c i : ℤ) * (d i : ℤ) }

/-- The adjoint `μ`-weights `{-d_i, 0, d_i}` of `𝔰𝔩₂^{(i)}` for a block with weights `{0, d_i}`. -/
def AdjointSL2Weights (d_i : ℕ) : Set ℤ :=
  { -(d_i : ℤ), 0, (d_i : ℤ) }

/-- The set of difference weights `w₁ - w₂` on `End(U)` for a module `U` whose weights lie
in an interval `[lo, hi]`. -/
def EndWeights (lo hi : ℤ) : Set ℤ :=
  { m | ∃ w₁ w₂ : ℤ, lo ≤ w₁ ∧ w₁ ≤ hi ∧ lo ≤ w₂ ∧ w₂ ≤ hi ∧ m = w₁ - w₂ }

/-! ## 4. Modular Period Rings, Fields, and Explicit Volume Regions -/

/-- All matrix entries of a collection of `2 × 2` complex period matrices. -/
def matEntries {I : Type*} (A : I → Mat2 ℂ) : Set ℂ :=
  { z | ∃ (i : I) (p q : Fin 2), z = A i p q }

/-- The effective modular polynomial subalgebra `k[t, (A_i)_i] ⊂ ℂ`. -/
noncomputable def modularRing (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ) : Subalgebra k ℂ :=
  Algebra.adjoin k (insert tPi (matEntries A))

/-- The extended modular Laurent subalgebra `k[t, t⁻¹, (A_i)_i] ⊂ ℂ`. -/
noncomputable def modularExtRing (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ) : Subalgebra k ℂ :=
  Algebra.adjoin k ({tPi, tPi⁻¹} ∪ matEntries A)

/-- The modular period field `K = k(t, (A_i)_i) ⊂ ℂ`. -/
noncomputable def modularField (k : Subfield ℂ) {I : Type*} (A : I → Mat2 ℂ) : IntermediateField k ℂ :=
  IntermediateField.adjoin k (insert tPi (matEntries A))

/-- The algebraic closure `K^alg ⊂ ℂ` of a subfield `K ⊂ ℂ`. -/
def algClosureInC (K : Subfield ℂ) : Set ℂ :=
  { z : ℂ | IsAlgebraic K z }

/-- Explicit compact semialgebraic region in `ℝ^{n+1}` (Corollary 4.4)
whose `(n+1)`-dimensional Lebesgue measure is `π^n`:
`S_n = { (u₁, …, u_n, y) ∈ [0,1]^n × ℝ : 0 ≤ y ≤ ∏_{j=1}^n 4/(1 + u_j²) }`. -/
def piPowRegion (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  { p | (∀ j : Fin n, p.1 j ∈ Set.Icc (0 : ℝ) 1) ∧
        0 ≤ p.2 ∧ p.2 ≤ ∏ j : Fin n, (4 : ℝ) / (1 + (p.1 j) ^ 2) }

/-! ## 5. Abstract Kontsevich–Zagier Period Environment and Wan Degree -/

/-- Abstract interface for the Kontsevich–Zagier period rings `P ⊂ P[1/π] ⊂ Frac(P) ⊂ ℂ`,
Wan semialgebraic volume degree `deg_Wan`, and the volume-dimension field tower `F_m`
over an algebraically closed base subfield `k ⊂ ℂ` (intended `k = Q̄`). -/
structure PeriodEnv (k : Subfield ℂ) where
  P : Subalgebra k ℂ
  P_ext : Subalgebra k ℂ
  FracP : IntermediateField k ℂ
  tPi_mem_P : tPi ∈ P
  P_ext_eq : (P_ext : Set ℂ) = (Algebra.adjoin k (insert tPi⁻¹ (P : Set ℂ)) : Set ℂ)
  FracP_eq : (FracP : Set ℂ) = (IntermediateField.adjoin k (P : Set ℂ) : Set ℂ)
  degWan : ℂ → ℕ
  degWan_zero : degWan 0 = 0
  towerField : ℕ → IntermediateField k ℂ
  towerField_eq : ∀ m, (towerField m : Set ℂ) =
    (IntermediateField.adjoin k { z : ℂ | z ∈ P ∧ degWan z ≤ m } : Set ℂ)
  towerField_one : (towerField 1 : Set ℂ) = (k : Set ℂ)

/-! ## 6. Derived Local Bridges for Peter–Weyl Weights and Orbit Descent (Sections 3–4) -/

/-- Derived local geometric bridge for the algebraic Peter–Weyl decomposition of
`k[H](x) = k[t, t⁻¹, (A_i)_i]`, the right-translation extreme-weight lower bound
(Lemma 4.1, derived from `[OAI-M, Thm. 7.3]`, `[BB03, Thm. 2.6]`, `[Bei12, §3.6]`,
and `[Fal88]`), and the Čech–Nash–Viu-Sos volume realization upper bound (Lemma 4.2,
derived from `[Gro66]` and `[VS15, §3]`).

Note: The polynomial-representative cost lower bound (`DWeight d w ≤ C`) is NOT assumed
here; it is derived in `c05` by combining `polyCost_volume_bound` (Lemma 4.2) with
`weight_lower_bound` (Lemma 4.1). -/
structure ModularPeterWeylData (k : Subfield ℂ) (env : PeriodEnv k)
    {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  hd : ∀ i : Fin r, 1 ≤ d i
  det_eq : ∀ i : Fin r, Matrix.det (A i) = tPi ^ (d i)
  /-- The finite set of irreducible `H`-representation weights `(b, a)` occurring in `z`. -/
  occurring : ℂ → Finset (PWWeight r)
  occurring_zero : occurring 0 = ∅
  occurring_nonempty : ∀ {z : ℂ}, z ∈ modularExtRing k A → z ≠ 0 → (occurring z).Nonempty
  /-- Scaling by a nonzero element of `k` preserves occurring weights. -/
  occurring_smul : ∀ {c : k} {z : ℂ}, c ≠ 0 → occurring ((c : ℂ) * z) = occurring z
  /-- Pure Tate power `t^b` occurs solely in `W_{b, 0}`. -/
  occurring_tPi_zpow : ∀ b : ℤ, occurring (tPi ^ b) = {⟨b, fun _ => 0⟩}
  /-- Any nonzero `k`-linear combination of entries of a single block `A_i` times `t^b`
  occurs solely in `W_{b, e_i}`. -/
  occurring_linear_entry :
    ∀ (i : Fin r) (b : ℤ) (c00 c10 c01 c11 : k),
      (c00 ≠ 0 ∨ c10 ≠ 0 ∨ c01 ≠ 0 ∨ c11 ≠ 0) →
      occurring (tPi ^ b * ((c00 : ℂ) * A i 0 0 + (c10 : ℂ) * A i 1 0 +
        (c01 : ℂ) * A i 0 1 + (c11 : ℂ) * A i 1 1)) = {⟨b, Pi.single i 1⟩}
  /-- The same-column quadratic product `(A_i)_{0,0} (A_i)_{1,0}` times `t^b` is a pure
  matrix coefficient of `s^b ⊗ Sym²(B_i)` (zero `det B_i` component). -/
  occurring_sym2_col :
    ∀ (i : Fin r) (b : ℤ),
      occurring (tPi ^ b * (A i 0 0 * A i 1 0)) = {⟨b, Pi.single i 2⟩}
  /-- Derived local bridge (Lemma 4.1): if `z ∈ P ∩ k[H](x)` has `deg_Wan(z) ≤ m`, then
  every `μ`-weight of every occurring `W_{b, a}` lies in `[0, m - 1]`. -/
  weight_lower_bound :
    ∀ {z : ℂ} {m : ℕ}, z ∈ modularExtRing k A → z ∈ env.P → env.degWan z ≤ m →
      ∀ w ∈ occurring z, ∀ μ ∈ IrrepWeights d w, 0 ≤ μ ∧ μ ≤ (m : ℤ) - 1
  /-- Derived local bridge (Lemma 4.2): if `z ∈ k[H](x)` has every occurring `b ≥ 0`,
  then `z ∈ P`, `z ∈ k[t, (A_i)_i]`, and (when `z ≠ 0`) `deg_Wan(z)` is at most
  `1 + max_{w ∈ occ(z)} D(w)`. -/
  effective_of_nonneg_b :
    ∀ {z : ℂ}, z ∈ modularExtRing k A → (∀ w ∈ occurring z, 0 ≤ w.b) →
      z ∈ env.P ∧ z ∈ modularRing k A ∧
        (∀ hne : (occurring z).Nonempty,
          (env.degWan z : ℤ) ≤ 1 + (occurring z).sup' hne (DWeight d))
  /-- Predicate `polyCostPred z C`: `z` admits a polynomial representative in `k[t, (A_i)_i]`
  whose maximum monomial weight (charging `1` to `t` and `d_i` to entries of `A_i`) is at most `C`. -/
  polyCostPred : ℂ → ℕ → Prop
  /-- Independent representative-to-volume realization bound (Lemma 4.2): any polynomial
  representative of cost `≤ C` realizes `z` as an effective period of Wan degree `≤ C + 1`. -/
  polyCost_volume_bound : ∀ {z : ℂ} {C : ℕ}, z ∈ modularRing k A → polyCostPred z C →
    z ∈ env.P ∧ (z ≠ 0 → env.degWan z ≤ C + 1)
  /-- The Peter–Weyl matrix coefficient expansion gives a polynomial representative of
  cost `max_{w ∈ occ(z)} D(w)` whenever every occurring `b ≥ 0`. -/
  polyCost_attained : ∀ {z : ℂ}, z ∈ modularRing k A → (∀ w ∈ occurring z, 0 ≤ w.b) →
    ∀ hne : (occurring z).Nonempty,
      polyCostPred z ((occurring z).sup' hne (DWeight d)).toNat

/-- Derived local geometric bridge for connected-fiber descent (Lemma 3.3, derived from
`[OAI-M, Thm. 7.3]`, Lemma 3.1, and Lemma 3.2) on a finite collection of `r` pairwise
twist-inequivalent non-CM newforms. -/
structure OrbitDescentData (k : Subfield ℂ) (env : PeriodEnv k)
    {r : ℕ} (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  pw : ModularPeterWeylData k env d A
  /-- Derived local descent bridge (Lemma 3.3, rational case): every fractional period
  algebraic over `K = k(t, (A_i)_i)` descends to `K`. -/
  frac_descent :
    ∀ {z : ℂ}, z ∈ env.FracP → z ∈ algClosureInC (modularField k A).toSubfield →
      z ∈ modularField k A
  /-- Derived local descent bridge (Lemma 3.3, regular case): every effective period
  algebraic over `K` descends to a regular function in `k[H](x)`. -/
  regular_descent :
    ∀ {z : ℂ}, z ∈ env.P → z ∈ algClosureInC (modularField k A).toSubfield →
      z ∈ modularExtRing k A
  /-- Derived local bridge (Lemma 4.2 + Prop. 5.1): every matrix entry `A_i p q` is an
  effective period. -/
  entries_mem_P : ∀ (i : Fin r) (p q : Fin 2), A i p q ∈ env.P

/-! ## 7. Adjoint Separation, Tower Supply, Modular Forms, and Section 6 Interfaces -/

/-- Separated hypothesis bundle for Proposition 4.5 (adjoint Sen/Hodge–Tate separation over
a base field `L ⊂ ℂ` generated over `k(t)` by auxiliary systems whose Hodge–Tate weights
lie in an interval `[lo, hi]` of length `≤ d_min - 1`).

Notice that:
1. Failure of the kernel `N = ker(J → J₀)` to cover the `i`-th `SL₂` factor is explicitly
   separated from the Lie weight obstruction (`not_covers_imp_adj_subset`).
2. The upper bound `trdeg_L L(A₁, …, A_r) ≤ 3r` is NOT assumed; it is proved directly in
   `c06` from `det A_i = t^{d_i} ∈ L`. -/
structure AdjointSeparationData (k : Subfield ℂ) (L : IntermediateField k ℂ)
    {r : ℕ} (d_min : ℕ) (d : Fin r → ℕ) (A : Fin r → Mat2 ℂ) where
  hd_min : 1 ≤ d_min
  hd_ge : ∀ i : Fin r, d_min ≤ d i
  tPi_mem_L : tPi ∈ L
  det_eq : ∀ i : Fin r, Matrix.det (A i) = tPi ^ (d i)
  /-- Normalized interval `[lo, hi]` of length `≤ d_min - 1` bounding all internal weight
  differences `w₁ - w₂ ∈ [1 - d_min, d_min - 1]` on the endomorphism spaces `End(U_α)`
  of the auxiliary defining modules of `J₀` (individual modules may start at different
  Hodge–Tate indices as long as each module's weight span has length `≤ d_min - 1`). -/
  lo : ℤ
  hi : ℤ
  h_len : hi - lo ≤ (d_min : ℤ) - 1
  /-- Predicate: the normal kernel `N = ker(J → J₀)` projects onto the `i`-th `SL₂` factor. -/
  kernelCoversFactor : Fin r → Prop
  /-- Lie-algebraic ideal-splitting step (Proposition 4.5): if `N` fails to cover factor `i`,
  then `J → PGL₂^{(i)}` factors through `J₀`, forcing `AdjointSL2Weights (d i) ⊆ EndWeights lo hi`. -/
  not_covers_imp_adj_subset :
    ∀ i : Fin r, ¬ kernelCoversFactor i → AdjointSL2Weights (d i) ⊆ EndWeights lo hi
  /-- Orbit-to-`trdeg` lower bound (`[OAI-M, Thm. 7.3]` on `N`): once `N` covers every `SL₂`
  factor, `trdeg_L L(A₁, …, A_r) ≥ 3r`. -/
  orbit_trdeg_ge :
    (∀ i : Fin r, kernelCoversFactor i) →
    (3 * r : Cardinal) ≤ Algebra.trdeg L (IntermediateField.adjoin L (matEntries A))

/-- Supply of arbitrarily many pairwise twist-inequivalent non-CM classical newforms
of every weight `m = d + 1 ≥ 2` (`[Ros24, Thm. 1.2]` + `[BH06]` Steinberg monodromy),
with entries lying in `F_m` (Lemma 4.2) and separated from `F_{m-1}(t)` (Prop. 4.5). -/
structure TowerNewformSupply (k : Subfield ℂ) (env : PeriodEnv k) (m : ℕ) where
  hm : 2 ≤ m
  /-- For every `r : ℕ`, there exist `r` pairwise twist-inequivalent non-CM newforms of weight `m`. -/
  family : ∀ r : ℕ, Σ' (A : Fin r → Mat2 ℂ),
    (∀ i p q, A i p q ∈ env.towerField m) ∧
    (tPi ∈ env.towerField m) ∧
    Nonempty (AdjointSeparationData k
      (IntermediateField.adjoin (env.towerField (m - 1)) {tPi} |>.restrictScalars k)
      (m - 1) (fun _ => m - 1) A)

/-- Classical modular form critical `L`-value normalization data (Prop. 5.2(1)), valid for
arbitrary nebentypus `ε_f` and weight `κ = d + 1 ≥ 2` (does NOT assume a Petersson relation). -/
structure ModularNormalizationData (k : Subfield ℂ) (d : ℕ) (A : Mat2 ℂ) where
  hd : 1 ≤ d
  det_eq : Matrix.det A = tPi ^ d
  /-- Critical `L`-values `L(f, j)` for `j : ℕ`. -/
  Lval : ℕ → ℂ
  /-- Mellin integral normalization (Prop. 5.2(1)): for `1 ≤ j ≤ d`,
  `t^{d - j} L(f, j) = α_j ω⁺ + β_j ω⁻` with `α_j, β_j ∈ k` (and `(α_j, β_j) ≠ (0, 0)` when `L(f, j) ≠ 0`). -/
  crit_lincomb : ∀ j : ℕ, 1 ≤ j → j ≤ d →
    ∃ α β : k, tPi ^ (d - j) * Lval j = (α : ℂ) * A 0 0 + (β : ℂ) * A 1 0 ∧
      (Lval j ≠ 0 → α ≠ 0 ∨ β ≠ 0)

/-- Real-coefficient (trivial nebentypus `ε_f = 1`, even weight `κ = d + 1`, odd `d`)
non-CM modular form Petersson norm normalization (Prop. 5.2(2), `[Shi76]`, `[Hab83]`). -/
structure RealCoeffPeterssonData (k : Subfield ℂ) (d : ℕ) (A : Mat2 ℂ) extends
    ModularNormalizationData k d A where
  d_odd : Odd d
  /-- Petersson norm `⟨f, f⟩`. -/
  petersson : ℂ
  /-- Strict positivity / nonvanishing of `⟨f, f⟩` implies `ω⁺ ω⁻ ≠ 0`. -/
  omega_prod_ne_zero : A 0 0 * A 1 0 ≠ 0
  /-- Shimura–Haberland Petersson identity (Prop. 5.2(2)): `⟨f, f⟩ ∈ kˣ · t^{-2d} ω⁺ ω⁻`. -/
  petersson_rel : ∃ lam : k, lam ≠ 0 ∧
    petersson = (lam : ℂ) * tPi ^ (-(2 * (d : ℤ))) * (A 0 0 * A 1 0)

/-- Full connected `ℓ`-adic monodromy and GPC data for a finite family of non-CM newforms
`g₁, …, g_m` with `R` twist-equivalence classes represented by `f₁, …, f_R` (Thm. 5.3–5.4).

Note: The transcendence degree upper bound `trdeg_k k(t, A₁, …, A_R) ≤ 1 + 3R` is NOT
assumed here; it is proved directly in `c09` from `det A_i = t^{d_i}`. Likewise,
`modularGroupDim R = 1 + 3R` is computed from `dim(𝔾_m) + ∑ dim(SL₂)`. -/
structure ModularGPCData (k : Subfield ℂ) (R : ℕ) (d : Fin R → ℕ) (A : Fin R → Mat2 ℂ) where
  hd : ∀ i : Fin R, 1 ≤ d i
  det_eq : ∀ i : Fin R, Matrix.det (A i) = tPi ^ (d i)
  /-- Full period field `k(P)` of `U = ℚ(-1) ⊕ ⨁ M_ℚ(g_j)` coincides with `k(t, A₁, …, A_R)`
  via algebraic twist correspondences (Thm. 5.3(1)). -/
  periodFieldU : IntermediateField k ℂ
  periodFieldU_eq : periodFieldU = modularField k A
  /-- Dimension of `G_ℓ°(U)` at each prime `ℓ`. -/
  dimG : ℕ → ℕ
  /-- Connected monodromy equals `H` at every prime `ℓ` (Thm. 5.3(2)), hence has dimension
  `modularGroupDim R` (`dim(𝔾_m) + ∑_{i : Fin R} dim(SL₂)`). -/
  dimG_eq_dimH : ∀ ℓ : ℕ, Nat.Prime ℓ → dimG ℓ = modularGroupDim R
  /-- Orbit lower bound (`[OAI-M, Thm. 7.3]`) at `ℓ = 2`: `dim G_2°(U) ≤ trdeg_k k(P)`. -/
  trdeg_ge_dimG2 : (dimG 2 : Cardinal) ≤ Algebra.trdeg k periodFieldU

/-- Concrete data for Ramanujan's `Δ ∈ S₁₂(SL₂(ℤ))` (`d = 11`, `R = 1`; Cor. 5.5 & Thm. 7.2). -/
structure RamanujanDeltaData (k : Subfield ℂ) (env : PeriodEnv k) (A : Fin 1 → Mat2 ℂ) where
  orbit : OrbitDescentData k env (fun _ => 11) A
  norm : RealCoeffPeterssonData k 11 (A 0)
  gpc : ModularGPCData k 1 (fun _ => 11) A
  /-- `L(Δ, m) > 0` for all `m ≥ 1` (from strict positivity of `Δ(iy)` on `(0, ∞)`). -/
  Lval_ne_zero : ∀ m : ℕ, 1 ≤ m → norm.Lval m ≠ 0
  /-- Parity refinement of Prop. 5.2(1) at `j = 1` (odd) and `j = 2` (even):
  `L(Δ, 1) ∈ kˣ t⁻¹⁰ ω⁺` and `L(Δ, 2) ∈ kˣ t⁻⁹ ω⁻`. -/
  L1_rel : ∃ c₁ : k, c₁ ≠ 0 ∧ norm.Lval 1 = (c₁ : ℂ) * tPi ^ (-10 : ℤ) * A 0 0 0
  L2_rel : ∃ c₂ : k, c₂ ≠ 0 ∧ norm.Lval 2 = (c₂ : ℂ) * tPi ^ (-9 : ℤ) * A 0 1 0
  /-- Rogers `[Rog13, §3 Thm. 2 & §4]`: `L(Δ, m) ∈ P` for every integer `m ≥ 12`. -/
  rogers_effective : ∀ m : ℕ, 12 ≤ m → norm.Lval m ∈ env.P
  /-- `A 0 0 0 ≠ 0` (nonzero first-kind period `ω_Δ⁺`). -/
  omega_plus_ne_zero : A 0 0 0 ≠ 0
  /-- `i ∈ k` (since `k = Q̄`). -/
  I_mem_k : Complex.I ∈ k

/-- Fiber product `T ×_Q H` of two groups over a common quotient `Q` via homomorphisms
`pT : T →* Q` and `pH : H →* Q`. -/
def GroupFiberProduct {T H Q : Type*} [Group T] [Group H] [Group Q]
    (pT : T →* Q) (pH : H →* Q) : Subgroup (T × H) where
  carrier := { x | pT x.1 = pH x.2 }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change pT (a.1 * b.1) = pH (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change pT a.1⁻¹ = pH a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- Pointwise stabilizer subgroup `{ γ : Γ | ∀ v ∈ W, γ • v = v }` of a subset `W`
under a group action `MulAction Γ T` (used in Lemma 6.1 / `c12`). -/
def pointwiseStabilizer {Γ T : Type*} [Group Γ] [MulAction Γ T] (W : Set T) :
    Subgroup Γ where
  carrier := { γ | ∀ v ∈ W, γ • v = v }
  one_mem' := fun v _ => one_smul Γ v
  mul_mem' := fun {a b} ha hb v hv => by rw [mul_smul, hb v hv, ha v hv]
  inv_mem' := fun {a} ha v hv => by
    have h := congrArg (fun x => a⁻¹ • x) (ha v hv)
    simpa [inv_smul_smul] using h.symm

/-- Left orthogonal complement `{ v : V | ∀ y ∈ K, B v y = 0 }` of a submodule `K`
with respect to a bilinear pairing `B : V →ₗ[F] V →ₗ[F] F` (used in Theorem 6.5 / `c15`). -/
def leftOrthogonal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (K : Submodule F V) : Submodule F V where
  carrier := { v | ∀ y ∈ K, B v y = 0 }
  add_mem' := fun {u v} hu hv y hy => by simp [hu y hy, hv y hy]
  zero_mem' := fun y _ => by simp
  smul_mem' := fun c {v} hv y hy => by simp [hv y hy]

end NonPeriods

end
