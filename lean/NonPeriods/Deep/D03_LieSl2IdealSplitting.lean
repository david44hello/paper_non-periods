-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Simplicity of `𝔰𝔩₂`, Product Ideal Dichotomy, Adjoint Weight Obstruction, and Ideal Rigidity

Pure-Mathlib Lie-algebraic proofs over an arbitrary characteristic-zero field `K`:

1. **`sl2_isSimple`** and **`sl2_ideal_eq_bot_or_eq_top`**: the trace-zero matrix Lie algebra
   `sl2 K := LieAlgebra.SpecialLinear.sl (Fin 2) K` is simple (`LieAlgebra.IsSimple K (sl2 K)`),
   with explicit Chevalley basis `(sl2H K, sl2E K, sl2F K)` satisfying `[H, E] = 2E`,
   `[H, F] = -2F`, `[E, F] = H`.
2. **`pi_sl2_ideal_factor_dichotomy`**: every Lie ideal `I` of the product `Fin r → sl2 K` either
   contains the `i`-th embedded factor `sl2Factor i` or projects to `0` on the `i`-th factor.
3. **`prop_4_5_lie_weight_obstruction`** (and **`prop_4_5_lie_weight_obstruction_of_end_embedding`**):
   unconditional Lie-algebraic elimination of the adjoint-separation ideal-splitting step
   (Proposition 4.5). If `πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)` and `π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀` are surjective Lie
   homomorphisms equivariant for weight operators `δ_𝔤`, `δ₀`, and `ad(diag(0, d_i))` on `sl2 K`,
   and the weights of `𝔤₀` lie in an interval-difference set `EndWeights lo hi` of span
   `hi - lo ≤ d_min - 1`, then for every `i` with `1 ≤ d_min ≤ d i`, `πH '' (ker π₀)` contains
   `sl2Factor i` and `proj_i ∘ πH` maps `ker π₀` surjectively onto `sl2 K`.
4. **`thm_6_2_lie_ideal_rigidity`**: any Lie ideal of `K × (Fin r → sl2 K)` (where `K` is the
   1-dimensional abelian Tate Lie algebra) projecting non-trivially to `K` and to every `sl2^{(i)}`
   equals `⊤`.
-/

@[expose] public section

open scoped BigOperators

namespace NonPeriods

/-! ## 1. The Lie Algebra `sl2 K` and Its Standard Basis `(H, E, F)` -/

/-- The trace-zero `2 × 2` matrix Lie algebra `𝔰𝔩₂(K)` over a commutative ring `K`. -/
abbrev sl2 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

section Sl2Basis

variable (K : Type*) [CommRing K]

/-- Standard Cartan element `H = diag(1, -1) ∈ 𝔰𝔩₂(K)`. -/
def sl2H : sl2 K :=
  ⟨Matrix.of ![![(1 : K), 0], ![0, -1]], by
    change Matrix.trace (Matrix.of ![![(1 : K), 0], ![0, -1]]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

/-- Standard raising element `E = [[0, 1], [0, 0]] ∈ 𝔰𝔩₂(K)`. -/
def sl2E : sl2 K :=
  ⟨Matrix.of ![![(0 : K), 1], ![0, 0]], by
    change Matrix.trace (Matrix.of ![![(0 : K), 1], ![0, 0]]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

/-- Standard lowering element `F = [[0, 0], [1, 0]] ∈ 𝔰𝔩₂(K)`. -/
def sl2F : sl2 K :=
  ⟨Matrix.of ![![(0 : K), 0], ![1, 0]], by
    change Matrix.trace (Matrix.of ![![(0 : K), 0], ![1, 0]]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

@[simp] theorem sl2H_val : (sl2H K).val = Matrix.of ![![(1 : K), 0], ![0, -1]] := rfl
@[simp] theorem sl2E_val : (sl2E K).val = Matrix.of ![![(0 : K), 1], ![0, 0]] := rfl
@[simp] theorem sl2F_val : (sl2F K).val = Matrix.of ![![(0 : K), 0], ![1, 0]] := rfl

/-- Standard bracket `[H, E] = 2 • E` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2H_sl2E : ⁅sl2H K, sl2E K⁆ = (2 : K) • sl2E K := by
  ext i j
  change ((sl2H K).val * (sl2E K).val - (sl2E K).val * (sl2H K).val) i j =
    (2 : K) * (sl2E K).val i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Standard bracket `[H, F] = (-2) • F` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2H_sl2F : ⁅sl2H K, sl2F K⁆ = (-2 : K) • sl2F K := by
  ext i j
  change ((sl2H K).val * (sl2F K).val - (sl2F K).val * (sl2H K).val) i j =
    (-2 : K) * (sl2F K).val i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Standard bracket `[E, F] = H` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2E_sl2F : ⁅sl2E K, sl2F K⁆ = sl2H K := by
  ext i j
  change ((sl2E K).val * (sl2F K).val - (sl2F K).val * (sl2E K).val) i j = (sl2H K).val i j
  fin_cases i <;> fin_cases j <;> simp

/-- Standard bracket `[E, H] = (-2) • E` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2E_sl2H : ⁅sl2E K, sl2H K⁆ = (-2 : K) • sl2E K := by
  rw [← lie_skew, bracket_sl2H_sl2E, neg_smul]

/-- Standard bracket `[F, H] = 2 • F` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2F_sl2H : ⁅sl2F K, sl2H K⁆ = (2 : K) • sl2F K := by
  rw [← lie_skew, bracket_sl2H_sl2F, neg_smul, neg_neg]

/-- Standard bracket `[F, E] = -H` in `𝔰𝔩₂(K)`. -/
theorem bracket_sl2F_sl2E : ⁅sl2F K, sl2E K⁆ = -sl2H K := by
  rw [← lie_skew, bracket_sl2E_sl2F]

variable {K}

/-- Every element of `𝔰𝔩₂(K)` decomposes uniquely in the `(H, E, F)` basis. -/
theorem sl2_decomp (X : sl2 K) :
    X = (X.val 0 0) • sl2H K + (X.val 0 1) • sl2E K + (X.val 1 0) • sl2F K := by
  have htr : X.val 0 0 + X.val 1 1 = 0 := by
    have h := X.property
    change Matrix.trace X.val = 0 at h
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  have h11 : X.val 1 1 = -(X.val 0 0) := eq_neg_of_add_eq_zero_right htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

/-- Coordinate equality criterion for `X = 0` in `𝔰𝔩₂(K)`. -/
theorem sl2_eq_zero_iff (X : sl2 K) :
    X = 0 ↔ X.val 0 0 = 0 ∧ X.val 0 1 = 0 ∧ X.val 1 0 = 0 := by
  constructor
  · intro h
    subst h
    simp
  · rintro ⟨h00, h01, h10⟩
    rw [sl2_decomp X, h00, h01, h10]
    simp

/-- Explicit `[E, X]` formula for `X ∈ 𝔰𝔩₂(K)`. -/
theorem bracket_sl2E_eq (X : sl2 K) :
    ⁅sl2E K, X⁆ = (-(2 : K) * X.val 0 0) • sl2E K + (X.val 1 0) • sl2H K := by
  conv_lhs => rw [sl2_decomp X]
  simp only [lie_add, lie_smul, bracket_sl2E_sl2H, bracket_sl2E_sl2F, lie_self, smul_zero, add_zero]
  rw [smul_smul, mul_comm (X.val 0 0) (-2 : K)]

/-- Explicit `[E, [E, X]]` formula for `X ∈ 𝔰𝔩₂(K)`. -/
theorem bracket_sl2E_bracket_sl2E_eq (X : sl2 K) :
    ⁅sl2E K, ⁅sl2E K, X⁆⁆ = (-(2 : K) * X.val 1 0) • sl2E K := by
  conv_lhs => arg 2; rw [bracket_sl2E_eq]
  rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add,
    bracket_sl2E_sl2H, smul_smul, mul_comm (X.val 1 0) (-2 : K)]

/-- Explicit `[H, X]` formula for `X ∈ 𝔰𝔩₂(K)`. -/
theorem bracket_sl2H_eq (X : sl2 K) :
    ⁅sl2H K, X⁆ = ((2 : K) * X.val 0 1) • sl2E K + (-(2 : K) * X.val 1 0) • sl2F K := by
  conv_lhs => rw [sl2_decomp X]
  simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add,
    bracket_sl2H_sl2E, bracket_sl2H_sl2F, smul_smul]
  rw [mul_comm (X.val 0 1) (2 : K), mul_comm (X.val 1 0) (-2 : K)]

end Sl2Basis

/-! ## 2. Simplicity of `sl2 K` over a Characteristic-Zero Field -/

section Sl2Simple

variable {K : Type*} [Field K]

/-- `sl2H K ≠ 0` over any field. -/
theorem sl2H_ne_zero : sl2H K ≠ 0 := by
  intro h
  have h00 : (sl2H K).val 0 0 = (0 : sl2 K).val 0 0 := congrArg (fun M => M.val 0 0) h
  simp at h00

/-- `𝔰𝔩₂(K)` is non-abelian over any field. -/
theorem sl2_not_isLieAbelian : ¬ IsLieAbelian (sl2 K) := by
  intro hab
  have h0 : ⁅sl2E K, sl2F K⁆ = 0 := trivial_lie_zero (sl2 K) (sl2 K) (sl2E K) (sl2F K)
  rw [bracket_sl2E_sl2F] at h0
  exact sl2H_ne_zero h0

variable [CharZero K]

/-- Any Lie ideal of `𝔰𝔩₂(K)` containing `sl2E K` equals `⊤`. -/
theorem sl2_ideal_eq_top_of_sl2E_mem {I : LieIdeal K (sl2 K)} (hE : sl2E K ∈ I) : I = ⊤ := by
  have hH : sl2H K ∈ I := by
    have hFE : ⁅sl2F K, sl2E K⁆ ∈ I := I.lie_mem hE
    rw [bracket_sl2F_sl2E] at hFE
    simpa using I.neg_mem hFE
  have hF : sl2F K ∈ I := by
    have hFH : ⁅sl2F K, sl2H K⁆ ∈ I := I.lie_mem hH
    rw [bracket_sl2F_sl2H] at hFH
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hsmul := I.smul_mem (2 : K)⁻¹ hFH
    simpa [smul_smul, inv_mul_cancel₀ h2] using hsmul
  rw [eq_top_iff]
  intro X _
  rw [sl2_decomp X]
  exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)

/-- Every Lie ideal of `𝔰𝔩₂(K)` over a characteristic-zero field is `⊥` or `⊤`. -/
theorem sl2_ideal_eq_bot_or_eq_top (I : LieIdeal K (sl2 K)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ X : sl2 K, X ∈ I ∧ X ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext X
      simp only [LieSubmodule.mem_bot]
      exact ⟨fun hX => h X hX, fun hX => hX ▸ I.zero_mem⟩
    rcases hex with ⟨X, hXI, hXne⟩
    have h2 : (-(2 : K)) ≠ 0 := neg_ne_zero.mpr two_ne_zero
    by_cases h10 : X.val 1 0 ≠ 0
    · have hEE : ⁅sl2E K, ⁅sl2E K, X⁆⁆ ∈ I := I.lie_mem (I.lie_mem hXI)
      rw [bracket_sl2E_bracket_sl2E_eq] at hEE
      have hc : -(2 : K) * X.val 1 0 ≠ 0 := mul_ne_zero h2 h10
      have hE : sl2E K ∈ I := by
        have hsmul := I.smul_mem (-(2 : K) * X.val 1 0)⁻¹ hEE
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
      exact sl2_ideal_eq_top_of_sl2E_mem hE
    · push Not at h10
      by_cases h00 : X.val 0 0 ≠ 0
      · have hEX : ⁅sl2E K, X⁆ ∈ I := I.lie_mem hXI
        rw [bracket_sl2E_eq, h10, zero_smul, add_zero] at hEX
        have hc : -(2 : K) * X.val 0 0 ≠ 0 := mul_ne_zero h2 h00
        have hE : sl2E K ∈ I := by
          have hsmul := I.smul_mem (-(2 : K) * X.val 0 0)⁻¹ hEX
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
        exact sl2_ideal_eq_top_of_sl2E_mem hE
      · push Not at h00
        have h01 : X.val 0 1 ≠ 0 := by
          intro h01
          exact hXne ((sl2_eq_zero_iff X).mpr ⟨h00, h01, h10⟩)
        have hXeq : X = (X.val 0 1) • sl2E K := by
          rw [sl2_decomp X, h00, h10]
          simp
        rw [hXeq] at hXI
        have hE : sl2E K ∈ I := by
          have hsmul := I.smul_mem (X.val 0 1)⁻¹ hXI
          rwa [smul_smul, inv_mul_cancel₀ h01, one_smul] at hsmul
        exact sl2_ideal_eq_top_of_sl2E_mem hE

/-- **Theorem 1 (`sl2_isSimple`):** `𝔰𝔩₂(K)` is a simple Lie algebra over any field `K` of
characteristic zero (`LieAlgebra.IsSimple K (sl2 K)`). -/
theorem sl2_isSimple : LieAlgebra.IsSimple K (sl2 K) where
  eq_bot_or_eq_top := sl2_ideal_eq_bot_or_eq_top
  non_abelian := sl2_not_isLieAbelian

/-- `𝔰𝔩₂(K)` has trivial center: every nonzero `X ∈ 𝔰𝔩₂(K)` has a nonzero bracket with either
`sl2H K` or `sl2E K`. -/
theorem sl2_exists_bracket_ne_zero {X : sl2 K} (hX : X ≠ 0) :
    ∃ Z : sl2 K, ⁅Z, X⁆ ≠ 0 := by
  by_cases hH : ⁅sl2H K, X⁆ ≠ 0
  · exact ⟨sl2H K, hH⟩
  · push Not at hH
    refine ⟨sl2E K, fun hE => hX ?_⟩
    rw [bracket_sl2H_eq] at hH
    have h01 : X.val 0 1 = 0 := by
      have h := congrArg (fun M : sl2 K => M.val 0 1) hH
      simp at h
      exact h
    have h10 : X.val 1 0 = 0 := by
      have h := congrArg (fun M : sl2 K => M.val 1 0) hH
      simp at h
      exact h
    rw [bracket_sl2E_eq, h10, zero_smul, add_zero] at hE
    have h00 : X.val 0 0 = 0 := by
      have h := congrArg (fun M : sl2 K => M.val 0 1) hE
      simp at h
      exact h
    exact (sl2_eq_zero_iff X).mpr ⟨h00, h01, h10⟩

end Sl2Simple

/-! ## 3. Product Lie Algebra `Fin r → sl2 K` and Ideal Factor Dichotomy -/

section Sl2ProdLie

variable {K : Type*} [CommRing K] {r : ℕ}

/-- Pointwise Lie ring structure on the finite product `Fin r → sl2 K`. -/
instance instLieRingSl2Pi (K : Type*) [CommRing K] (r : ℕ) : LieRing (Fin r → sl2 K) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := by ext i : 1; exact add_lie (x i) (y i) (z i)
  lie_add x y z := by ext i : 1; exact lie_add (x i) (y i) (z i)
  lie_self x := by ext i : 1; exact lie_self (x i)
  leibniz_lie x y z := by ext i : 1; exact leibniz_lie (x i) (y i) (z i)

@[simp]
theorem sl2Pi_bracket_apply (x y : Fin r → sl2 K) (i : Fin r) :
    ⁅x, y⁆ i = ⁅x i, y i⁆ := rfl

/-- Pointwise `K`-Lie algebra structure on `Fin r → sl2 K`. -/
instance instLieAlgebraSl2Pi (K : Type*) [CommRing K] (r : ℕ) :
    LieAlgebra K (Fin r → sl2 K) where
  lie_smul c x y := by ext i : 1; exact lie_smul c (x i) (y i)

/-- Coordinate projection `Fin r → sl2 K →ₗ⁅K⁆ sl2 K` onto the `i`-th simple factor. -/
def sl2Proj (i : Fin r) : (Fin r → sl2 K) →ₗ⁅K⁆ sl2 K where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

@[simp]
theorem sl2Proj_apply (i : Fin r) (x : Fin r → sl2 K) : sl2Proj i x = x i := rfl

/-- Coordinate inclusion `sl2 K →ₗ⁅K⁆ (Fin r → sl2 K)` into the `i`-th simple factor. -/
def sl2Inl (i : Fin r) : sl2 K →ₗ⁅K⁆ (Fin r → sl2 K) where
  toFun X := Pi.single i X
  map_add' X Y := by
    ext j : 1
    by_cases hij : j = i <;> simp [hij]
  map_smul' c X := by
    ext j : 1
    by_cases hij : j = i <;> simp [hij]
  map_lie' := fun {X Y} => by
    ext j : 1
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]

@[simp]
theorem sl2Inl_apply (i : Fin r) (X : sl2 K) : sl2Inl i X = Pi.single i X := rfl

/-- Bracket of an embedded `i`-th factor element with any tuple isolates the `i`-th coordinate. -/
theorem bracket_sl2Inl_eq (i : Fin r) (Z : sl2 K) (x : Fin r → sl2 K) :
    ⁅sl2Inl i Z, x⁆ = sl2Inl i ⁅Z, x i⁆ := by
  ext j : 1
  by_cases hij : j = i
  · subst hij; simp
  · simp [Pi.single_eq_of_ne hij]

/-- The `i`-th embedded factor `sl2Factor i` as a `LieIdeal K (Fin r → sl2 K)`. -/
def sl2Factor (i : Fin r) : LieIdeal K (Fin r → sl2 K) where
  carrier := { x | ∀ j : Fin r, j ≠ i → x j = 0 }
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := rfl
  smul_mem' c {x} hx j hj := by simp [hx j hj]
  lie_mem {x y} hy j hj := by simp [hy j hj]

theorem mem_sl2Factor_iff {i : Fin r} {x : Fin r → sl2 K} :
    x ∈ sl2Factor i ↔ ∀ j : Fin r, j ≠ i → x j = 0 := Iff.rfl

theorem sl2Inl_mem_sl2Factor (i : Fin r) (X : sl2 K) : sl2Inl i X ∈ sl2Factor i := by
  intro j hj
  simp [Pi.single_eq_of_ne hj]

theorem sl2Factor_le_iff {i : Fin r} {I : LieIdeal K (Fin r → sl2 K)} :
    sl2Factor i ≤ I ↔ ∀ X : sl2 K, sl2Inl i X ∈ I := by
  constructor
  · intro h X
    exact h (sl2Inl_mem_sl2Factor i X)
  · intro h x hx
    have hxeq : x = sl2Inl i (x i) := by
      ext j : 1
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij, hx j hij]
    rw [hxeq]
    exact h (x i)

end Sl2ProdLie

section Sl2ProdDichotomy

variable {K : Type*} [Field K] [CharZero K] {r : ℕ}

/-- Pullback of a Lie ideal `I` of `Fin r → sl2 K` along the `i`-th embedding `sl2Inl i`. -/
def sl2FactorPullback (I : LieIdeal K (Fin r → sl2 K)) (i : Fin r) : LieIdeal K (sl2 K) where
  carrier := { X : sl2 K | sl2Inl i X ∈ I }
  add_mem' {X Y} hX hY := by
    change sl2Inl i (X + Y) ∈ I
    rw [map_add]
    exact I.add_mem hX hY
  zero_mem' := by
    change sl2Inl i 0 ∈ I
    rw [map_zero]
    exact I.zero_mem
  smul_mem' c {X} hX := by
    change sl2Inl i (c • X) ∈ I
    rw [map_smul]
    exact I.smul_mem c hX
  lie_mem {X Y} hY := by
    change sl2Inl i ⁅X, Y⁆ ∈ I
    rw [LieHom.map_lie]
    exact I.lie_mem hY

/-- **Theorem 2 (`pi_sl2_ideal_factor_dichotomy`):** For any Lie ideal `I` of `Fin r → sl2 K`
and any factor index `i : Fin r`, either `I` contains the entire `i`-th factor `sl2Factor i`
or the `i`-th projection vanishes identically on `I`. -/
theorem pi_sl2_ideal_factor_dichotomy (I : LieIdeal K (Fin r → sl2 K)) (i : Fin r) :
    sl2Factor i ≤ I ∨ ∀ x ∈ I, x i = 0 := by
  by_cases hzero : ∀ x ∈ I, x i = 0
  · exact Or.inr hzero
  · left
    push Not at hzero
    rcases hzero with ⟨x, hxI, hxi_ne⟩
    rcases sl2_exists_bracket_ne_zero hxi_ne with ⟨Z, hZX_ne⟩
    let J : LieIdeal K (sl2 K) := sl2FactorPullback I i
    have hmem : ⁅Z, x i⁆ ∈ J := by
      change sl2Inl i ⁅Z, x i⁆ ∈ I
      rw [← bracket_sl2Inl_eq]
      exact I.lie_mem hxI
    have hJne : J ≠ ⊥ := by
      intro hbot
      have h0 : ⁅Z, x i⁆ ∈ (⊥ : LieIdeal K (sl2 K)) := hbot ▸ hmem
      exact hZX_ne (by simpa using h0)
    have hJtop : J = ⊤ := (sl2_ideal_eq_bot_or_eq_top J).resolve_left hJne
    rw [sl2Factor_le_iff]
    intro X
    have hXJ : X ∈ J := by rw [hJtop]; trivial
    exact hXJ

/-- Equivalent set-image formulation of `pi_sl2_ideal_factor_dichotomy`: either `sl2Factor i ≤ I`
or `(sl2Proj i) '' (I : Set _) = {0}`. -/
theorem pi_sl2_ideal_factor_dichotomy_image (I : LieIdeal K (Fin r → sl2 K)) (i : Fin r) :
    sl2Factor i ≤ I ∨ sl2Proj i '' (I : Set (Fin r → sl2 K)) = {0} := by
  rcases pi_sl2_ideal_factor_dichotomy I i with hle | hzero
  · exact Or.inl hle
  · right
    ext Y
    simp only [Set.mem_image, SetLike.mem_coe, sl2Proj_apply, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hxI, rfl⟩
      exact hzero x hxI
    · rintro rfl
      exact ⟨0, I.zero_mem, rfl⟩

/-- Equivalent characterization: `sl2Factor i ≤ I ↔ ∃ x ∈ I, x i ≠ 0`. -/
theorem sl2Factor_le_iff_exists_proj_ne_zero (I : LieIdeal K (Fin r → sl2 K)) (i : Fin r) :
    sl2Factor i ≤ I ↔ ∃ x ∈ I, x i ≠ 0 := by
  constructor
  · intro hle
    exact ⟨sl2Inl i (sl2H K), hle (sl2Inl_mem_sl2Factor i (sl2H K)), by simpa using sl2H_ne_zero⟩
  · rintro ⟨x, hxI, hxi⟩
    exact (pi_sl2_ideal_factor_dichotomy I i).resolve_right (fun h => hxi (h x hxI))

end Sl2ProdDichotomy

/-! ## 4. Adjoint Weight Obstruction (Proposition 4.5 — Eliminating `not_covers_imp_adj_subset`) -/

section Prop45AdDiag

variable {K : Type*} [Field K]

/-- The explicit diagonal adjoint weight derivation `ad(diag(0, d_i))` on `𝔰𝔩₂(K)`,
mapping `X ↦ diag(0, d_i) * X - X * diag(0, d_i)`. -/
def adDiagSl2 (d_i : ℕ) : sl2 K →ₗ[K] sl2 K where
  toFun X :=
    let D : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![0, (d_i : K)]
    ⟨D * X.val - X.val * D, by
      change Matrix.trace (D * X.val - X.val * D) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X.val D, sub_self]⟩
  map_add' X Y := by
    ext i j
    change (Matrix.diagonal ![0, (d_i : K)] * (X.val + Y.val) -
      (X.val + Y.val) * Matrix.diagonal ![0, (d_i : K)]) i j = _
    simp [mul_add, add_mul, sub_eq_add_neg]
    ring
  map_smul' c X := by
    ext i j
    change (Matrix.diagonal ![0, (d_i : K)] * (c • X.val) -
      (c • X.val) * Matrix.diagonal ![0, (d_i : K)]) i j = _
    simp [mul_sub]

/-- `sl2H K` has eigenvalue `0` under `adDiagSl2 d_i`. -/
theorem adDiagSl2_sl2H (d_i : ℕ) : adDiagSl2 d_i (sl2H K) = 0 := by
  ext i j
  change ((Matrix.diagonal ![0, (d_i : K)] : Matrix (Fin 2) (Fin 2) K) * (sl2H K).val -
    (sl2H K).val * Matrix.diagonal ![0, (d_i : K)]) i j = 0
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `sl2E K` has eigenvalue `-d_i` under `adDiagSl2 d_i`. -/
theorem adDiagSl2_sl2E (d_i : ℕ) :
    adDiagSl2 d_i (sl2E K) = (-(d_i : ℤ) : K) • sl2E K := by
  ext i j
  change ((Matrix.diagonal ![0, (d_i : K)] : Matrix (Fin 2) (Fin 2) K) * (sl2E K).val -
    (sl2E K).val * Matrix.diagonal ![0, (d_i : K)]) i j = (-(d_i : ℤ) : K) * (sl2E K).val i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `sl2F K` has eigenvalue `+d_i` under `adDiagSl2 d_i`. -/
theorem adDiagSl2_sl2F (d_i : ℕ) :
    adDiagSl2 d_i (sl2F K) = ((d_i : ℤ) : K) • sl2F K := by
  ext i j
  change ((Matrix.diagonal ![0, (d_i : K)] : Matrix (Fin 2) (Fin 2) K) * (sl2F K).val -
    (sl2F K).val * Matrix.diagonal ![0, (d_i : K)]) i j = ((d_i : ℤ) : K) * (sl2F K).val i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Coordinate functional `X ↦ X.val p q` on `𝔰𝔩₂(K)`. -/
def sl2EntryFunctional (p q : Fin 2) : sl2 K →ₗ[K] K where
  toFun X := X.val p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sl2EntryFunctional_apply (p q : Fin 2) (X : sl2 K) :
    sl2EntryFunctional (K := K) p q X = X.val p q := rfl

theorem sl2EntryFunctional_00_adDiagSl2 (d_i : ℕ) (X : sl2 K) :
    sl2EntryFunctional 0 0 (adDiagSl2 d_i X) = ((0 : ℤ) : K) * sl2EntryFunctional 0 0 X := by
  change (Matrix.diagonal ![0, (d_i : K)] * X.val - X.val * Matrix.diagonal ![0, (d_i : K)]) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2EntryFunctional_01_adDiagSl2 (d_i : ℕ) (X : sl2 K) :
    sl2EntryFunctional 0 1 (adDiagSl2 d_i X) =
      ((-(d_i : ℤ) : ℤ) : K) * sl2EntryFunctional 0 1 X := by
  change (Matrix.diagonal ![0, (d_i : K)] * X.val - X.val * Matrix.diagonal ![0, (d_i : K)]) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem sl2EntryFunctional_10_adDiagSl2 (d_i : ℕ) (X : sl2 K) :
    sl2EntryFunctional 1 0 (adDiagSl2 d_i X) = ((d_i : ℤ) : K) * sl2EntryFunctional 1 0 X := by
  change (Matrix.diagonal ![0, (d_i : K)] * X.val - X.val * Matrix.diagonal ![0, (d_i : K)]) 1 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Adjoint weight operator `adEnd H f := H ∘ₗ f - f ∘ₗ H` on `Module.End K U`. -/
def adEnd {U : Type*} [AddCommGroup U] [Module K U] (H : Module.End K U) :
    Module.End K (Module.End K U) where
  toFun f := H.comp f - f.comp H
  map_add' f g := by
    ext u
    simp [sub_eq_add_neg]
    abel
  map_smul' c f := by
    ext u
    simp [smul_sub]

/-- Ordered composition product `∏_{m ∈ ms} (δ - m • id)` in `Module.End K V`. -/
def shiftProd {V : Type*} [AddCommGroup V] [Module K V]
    (δ : Module.End K V) : List ℤ → Module.End K V
  | [] => 1
  | m :: ms => (δ - (m : K) • LinearMap.id) * shiftProd δ ms

@[simp]
theorem shiftProd_nil {V : Type*} [AddCommGroup V] [Module K V] (δ : Module.End K V) :
    shiftProd δ [] = 1 := rfl

@[simp]
theorem shiftProd_cons {V : Type*} [AddCommGroup V] [Module K V] (δ : Module.End K V)
    (m : ℤ) (ms : List ℤ) :
    shiftProd δ (m :: ms) = (δ - (m : K) • LinearMap.id) * shiftProd δ ms := rfl

private theorem shift_comm {V : Type*} [AddCommGroup V] [Module K V]
    (δ : Module.End K V) (a b : ℤ) :
    ((δ - (a : K) • LinearMap.id) : Module.End K V) * (δ - (b : K) • LinearMap.id) =
    (δ - (b : K) • LinearMap.id) * (δ - (a : K) • LinearMap.id) := by
  ext x
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, smul_sub, smul_smul, mul_comm (a : K) (b : K)]
  abel

private theorem shiftProd_comm_left {V : Type*} [AddCommGroup V] [Module K V]
    (δ : Module.End K V) (a : ℤ) (ms : List ℤ) :
    (δ - (a : K) • LinearMap.id) * shiftProd δ ms =
    shiftProd δ ms * (δ - (a : K) • LinearMap.id) := by
  induction ms with
  | nil => simp
  | cons b ms ih =>
    simp only [shiftProd_cons]
    rw [← mul_assoc, shift_comm δ a b, mul_assoc, ih, ← mul_assoc]

/-- `shiftProd δ ms` annihilates any eigenvector of `δ` whose eigenvalue appears in `ms`. -/
private theorem shiftProd_apply_eq_zero_of_mem {V : Type*} [AddCommGroup V] [Module K V]
    (δ : Module.End K V) (ms : List ℤ) (m₀ : ℤ) (hm₀ : m₀ ∈ ms) (v : V)
    (hv : δ v = (m₀ : K) • v) :
    shiftProd δ ms v = 0 := by
  induction ms with
  | nil => cases hm₀
  | cons a ms ih =>
    simp only [List.mem_cons] at hm₀
    rcases hm₀ with rfl | htail
    · rw [shiftProd_cons, shiftProd_comm_left, Module.End.mul_apply]
      have h0 : ((δ - (m₀ : K) • LinearMap.id) : Module.End K V) v = 0 := by simp [hv]
      rw [h0, map_zero]
    · rw [shiftProd_cons, Module.End.mul_apply, ih htail, map_zero]

/-- If `U` has a finite eigenbasis for `H_U` with weights in `[lo, hi]` of span `≤ d_min - 1`,
then `shiftProd (adEnd H_U) ms = 0` on `Module.End K U` for any list `ms` covering
`[1 - d_min, d_min - 1]`. -/
theorem shiftProd_adEnd_eq_zero_of_eigenbasis
    {U ι : Type*} [AddCommGroup U] [Module K U] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) (H_U : Module.End K U)
    (wt : ι → ℤ) (lo hi : ℤ) (d_min : ℕ) (ms : List ℤ)
    (hms : ∀ m : ℤ, 1 - (d_min : ℤ) ≤ m → m ≤ (d_min : ℤ) - 1 → m ∈ ms)
    (heig : ∀ j : ι, H_U (b j) = (wt j : K) • b j)
    (hlo : ∀ j : ι, lo ≤ wt j) (hhi : ∀ j : ι, wt j ≤ hi)
    (h_len : hi - lo ≤ (d_min : ℤ) - 1) :
    shiftProd (adEnd H_U) ms = 0 := by
  let E : ι → ι → Module.End K U := fun j k =>
    b.constr K (fun l => if l = k then b j else 0)
  have hE_apply : ∀ j k l : ι, E j k (b l) = if l = k then b j else 0 :=
    fun j k l => b.constr_basis K _ l
  have hE_eig : ∀ j k : ι, adEnd H_U (E j k) = ((wt j - wt k : ℤ) : K) • E j k := by
    intro j k
    apply b.ext
    intro l
    simp only [adEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, hE_apply, heig, map_smul]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte, heig, Int.cast_sub, sub_smul]
    · simp [hlk]
  have hE_ann : ∀ j k : ι, shiftProd (adEnd H_U) ms (E j k) = 0 := by
    intro j k
    have hmem : wt j - wt k ∈ ms := by
      apply hms
      · have hj1 := hlo j; have hk2 := hhi k; omega
      · have hj2 := hhi j; have hk1 := hlo k; omega
    exact shiftProd_apply_eq_zero_of_mem (adEnd H_U) ms (wt j - wt k) hmem (E j k) (hE_eig j k)
  ext f
  have hf_decomp : f = ∑ j : ι, ∑ k : ι, (b.repr (f (b k)) j) • E j k := by
    apply b.ext
    intro l
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hE_apply, smul_ite, smul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (b.sum_repr (f (b l))).symm
  have hzero : shiftProd (adEnd H_U) ms f = 0 := by
    conv_lhs => rw [hf_decomp]
    simp only [map_sum, map_smul, hE_ann, smul_zero, Finset.sum_const_zero]
  simp [hzero]

end Prop45AdDiag

section Prop45WeightObstruction

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- If a linear functional `φ` is an eigenvector of `δ` with eigenvalue `μ : ℤ`, then
`φ (((δ - m • id) ^ k) x) = (μ - m)^k * φ x`. -/
private theorem functional_pow_sub_smul {V : Type*} [AddCommGroup V] [Module K V]
    (δ : Module.End K V) (φ : V →ₗ[K] K) (μ m : ℤ)
    (hφ : ∀ x : V, φ (δ x) = (μ : K) * φ x) (k : ℕ) (x : V) :
    φ ((((δ - (m : K) • LinearMap.id) : Module.End K V) ^ k) x) =
      ((μ : K) - (m : K)) ^ k * φ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, hφ, smul_eq_mul]
    ring

omit [CharZero K] in
/-- Equivariance of powers of shifted operators under an intertwining linear map. -/
private theorem map_pow_sub_smul {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (δV : Module.End K V) (δW : Module.End K W) (ψ : V →ₗ[K] W)
    (heq : ∀ v : V, ψ (δV v) = δW (ψ v)) (m : ℤ) (k : ℕ) (v : V) :
    ψ ((((δV - (m : K) • LinearMap.id) : Module.End K V) ^ k) v) =
      (((δW - (m : K) • LinearMap.id) : Module.End K W) ^ k) (ψ v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    simp [heq]

/-- If a surjective `δ`-equivariant linear map `ψ : V →ₗ[K] W` lands in a space with a nonzero
dual eigenvector `φ` of eigenvalue `μ : ℤ`, and `V` is spanned by its generalized `δV`-eigenspaces
for weights in `W₀ : Set ℤ`, then necessarily `μ ∈ W₀`. -/
theorem dual_eigenvalue_mem_of_surjective_equivariant
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (δV : Module.End K V) (δW : Module.End K W) (ψ : V →ₗ[K] W)
    (hsurj : Function.Surjective ψ)
    (heq : ∀ v : V, ψ (δV v) = δW (ψ v))
    (W₀ : Set ℤ)
    (hspan : ⨆ m ∈ W₀, ⨆ k : ℕ,
      LinearMap.ker (((δV - (m : K) • LinearMap.id) : Module.End K V) ^ k) = ⊤)
    (μ : ℤ) (φ : W →ₗ[K] K) (hφ_ne : φ ≠ 0)
    (hφ_eig : ∀ w : W, φ (δW w) = (μ : K) * φ w) :
    μ ∈ W₀ := by
  by_contra hμ
  have hker_top : LinearMap.ker (φ.comp ψ) = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine iSup₂_le fun m hm => iSup_le fun k v hv => ?_
    rw [LinearMap.mem_ker] at hv ⊢
    change φ (ψ v) = 0
    have h0 : φ (ψ ((((δV - (m : K) • LinearMap.id) : Module.End K V) ^ k) v)) = 0 := by
      rw [hv, map_zero, map_zero]
    rw [map_pow_sub_smul δV δW ψ heq m k v,
      functional_pow_sub_smul δW φ μ m hφ_eig k (ψ v)] at h0
    have hne_int : (μ : ℤ) ≠ m := fun he => hμ (he ▸ hm)
    have hne : (μ : K) - (m : K) ≠ 0 := by
      intro hsub
      exact hne_int (Int.cast_injective (sub_eq_zero.mp hsub))
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k hne)
  apply hφ_ne
  ext w
  rcases hsurj w with ⟨v, rfl⟩
  have hv : v ∈ LinearMap.ker (φ.comp ψ) := by rw [hker_top]; trivial
  exact LinearMap.mem_ker.mp hv

/-- **Proposition 4.5 (Exact Weight-Inclusion Step — Eliminates `not_covers_imp_adj_subset`):**
Let `πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)` and `π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀` be surjective Lie homomorphisms
equivariant for weight operators `δ_𝔤`, `δ₀`, and `adDiagSl2 (d i)` on `sl2 K`. If `𝔤₀` is
spanned by its generalized `δ₀`-eigenspaces with weights in `W₀ : Set ℤ`, and `πH '' (ker π₀)`
fails to contain `sl2Factor i`, then `AdjointSL2Weights (d i) ⊆ W₀`. -/
theorem prop_4_5_weight_inclusion_of_not_covers
    {𝔤 𝔤₀ : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔤₀] [LieAlgebra K 𝔤₀]
    {r : ℕ} (d : Fin r → ℕ)
    (πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)) (π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀)
    (hπH_surj : Function.Surjective πH) (hπ₀_surj : Function.Surjective π₀)
    (δ_𝔤 : Module.End K 𝔤) (δ₀ : Module.End K 𝔤₀)
    (hδ₀ : ∀ x : 𝔤, π₀ (δ_𝔤 x) = δ₀ (π₀ x))
    (hδH : ∀ (i : Fin r) (x : 𝔤), (πH (δ_𝔤 x)) i = adDiagSl2 (d i) ((πH x) i))
    (W₀ : Set ℤ)
    (hspan : ⨆ m ∈ W₀, ⨆ k : ℕ,
      LinearMap.ker (((δ₀ - (m : K) • LinearMap.id) : Module.End K 𝔤₀) ^ k) = ⊤)
    (i : Fin r)
    (hnot : ¬ sl2Factor i ≤ LieIdeal.map πH π₀.ker) :
    AdjointSL2Weights (d i) ⊆ W₀ := by
  have hzero : ∀ y ∈ LieIdeal.map πH π₀.ker, y i = 0 :=
    (pi_sl2_ideal_factor_dichotomy (LieIdeal.map πH π₀.ker) i).resolve_left hnot
  have hker_le : ∀ x : 𝔤, π₀ x = 0 → (πH x) i = 0 := by
    intro x hx
    have hmem : πH x ∈ LieIdeal.map πH π₀.ker := LieIdeal.mem_map (I := π₀.ker) hx
    exact hzero (πH x) hmem
  have hwell : ∀ x₁ x₂ : 𝔤, π₀ x₁ = π₀ x₂ → (πH x₁) i = (πH x₂) i := by
    intro x₁ x₂ h
    have hsub : π₀ (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 := hker_le (x₁ - x₂) hsub
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let s : 𝔤₀ → 𝔤 := fun u => Classical.choose (hπ₀_surj u)
  have hs : ∀ u : 𝔤₀, π₀ (s u) = u := fun u => Classical.choose_spec (hπ₀_surj u)
  let ψ : 𝔤₀ →ₗ[K] sl2 K :=
    { toFun := fun u => (πH (s u)) i
      map_add' := fun u v => by
        have h := hwell (s (u + v)) (s u + s v) (by rw [map_add, hs, hs, hs])
        simpa [map_add] using h
      map_smul' := fun c u => by
        have h := hwell (s (c • u)) (c • s u) (by rw [map_smul, hs, hs])
        simpa [map_smul] using h }
  have hψ_comp : ∀ x : 𝔤, ψ (π₀ x) = (πH x) i := fun x => hwell (s (π₀ x)) x (hs (π₀ x))
  have hψ_surj : Function.Surjective ψ := by
    intro X
    rcases hπH_surj (sl2Inl i X) with ⟨x, hx⟩
    refine ⟨π₀ x, ?_⟩
    rw [hψ_comp, hx]
    simp
  have hψ_eq : ∀ u : 𝔤₀, ψ (δ₀ u) = adDiagSl2 (d i) (ψ u) := by
    intro u
    rcases hπ₀_surj u with ⟨x, rfl⟩
    rw [← hδ₀ x, hψ_comp, hδH i x, hψ_comp]
  have hneg_mem : -(d i : ℤ) ∈ W₀ :=
    dual_eigenvalue_mem_of_surjective_equivariant δ₀ (adDiagSl2 (d i)) ψ hψ_surj hψ_eq W₀ hspan
      (-(d i : ℤ)) (sl2EntryFunctional 0 1)
      (by intro h; have h1 := congrArg (fun f => f (sl2E K)) h; simp at h1)
      (sl2EntryFunctional_01_adDiagSl2 (d i))
  have hzero_mem : (0 : ℤ) ∈ W₀ :=
    dual_eigenvalue_mem_of_surjective_equivariant δ₀ (adDiagSl2 (d i)) ψ hψ_surj hψ_eq W₀ hspan
      (0 : ℤ) (sl2EntryFunctional 0 0)
      (by intro h; have h1 := congrArg (fun f => f (sl2H K)) h; simp at h1)
      (sl2EntryFunctional_00_adDiagSl2 (d i))
  have hpos_mem : (d i : ℤ) ∈ W₀ :=
    dual_eigenvalue_mem_of_surjective_equivariant δ₀ (adDiagSl2 (d i)) ψ hψ_surj hψ_eq W₀ hspan
      (d i : ℤ) (sl2EntryFunctional 1 0)
      (by intro h; have h1 := congrArg (fun f => f (sl2F K)) h; simp at h1)
      (sl2EntryFunctional_10_adDiagSl2 (d i))
  intro μ hμ
  simp only [AdjointSL2Weights, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl
  · exact hneg_mem
  · exact hzero_mem
  · exact hpos_mem

/-- **Theorem 3 (`prop_4_5_lie_weight_obstruction`):** Unconditional Lie-algebraic proof of
Proposition 4.5. If `𝔤₀` is spanned by generalized `δ₀`-eigenspaces with weights in
`EndWeights lo hi` where `hi - lo ≤ d_min - 1`, then for every `i : Fin r` with `1 ≤ d_min ≤ d i`:
1. `sl2Factor i ≤ LieIdeal.map πH π₀.ker`, and
2. `proj_i ∘ πH` maps `ker π₀` surjectively onto `sl2 K`. -/
theorem prop_4_5_lie_weight_obstruction
    {𝔤 𝔤₀ : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔤₀] [LieAlgebra K 𝔤₀]
    {r : ℕ} (d_min : ℕ) (d : Fin r → ℕ) (lo hi : ℤ)
    (hd_min : 1 ≤ d_min) (hd_ge : ∀ i : Fin r, d_min ≤ d i)
    (h_len : hi - lo ≤ (d_min : ℤ) - 1)
    (πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)) (π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀)
    (hπH_surj : Function.Surjective πH) (hπ₀_surj : Function.Surjective π₀)
    (δ_𝔤 : Module.End K 𝔤) (δ₀ : Module.End K 𝔤₀)
    (hδ₀ : ∀ x : 𝔤, π₀ (δ_𝔤 x) = δ₀ (π₀ x))
    (hδH : ∀ (i : Fin r) (x : 𝔤), (πH (δ_𝔤 x)) i = adDiagSl2 (d i) ((πH x) i))
    (hspan : ⨆ m ∈ EndWeights lo hi, ⨆ k : ℕ,
      LinearMap.ker (((δ₀ - (m : K) • LinearMap.id) : Module.End K 𝔤₀) ^ k) = ⊤) :
    ∀ i : Fin r,
      sl2Factor i ≤ LieIdeal.map πH π₀.ker ∧
      Function.Surjective (fun x : π₀.ker => (πH x.1) i) := by
  have _ := hd_min
  intro i
  have hle : sl2Factor i ≤ LieIdeal.map πH π₀.ker := by
    by_contra hnot
    have hsub := prop_4_5_weight_inclusion_of_not_covers d πH π₀ hπH_surj hπ₀_surj
      δ_𝔤 δ₀ hδ₀ hδH (EndWeights lo hi) hspan i hnot
    have hmem : (d i : ℤ) ∈ EndWeights lo hi :=
      hsub (by simp [AdjointSL2Weights])
    rcases hmem with ⟨w₁, w₂, hlo₁, hhi₁, hlo₂, hhi₂, heq⟩
    have hdi : (d_min : ℤ) ≤ (d i : ℤ) := by exact_mod_cast hd_ge i
    omega
  refine ⟨hle, fun X => ?_⟩
  have hmem : sl2Inl i X ∈ LieIdeal.map πH π₀.ker := hle (sl2Inl_mem_sl2Factor i X)
  have hex := LieIdeal.mem_map_of_surjective hπH_surj hmem
  rcases hex with ⟨x, hxmap⟩
  refine ⟨x, ?_⟩
  have hxi : (πH x.1) i = (sl2Inl i X) i := congrFun hxmap i
  simpa using hxi

/-- **Proposition 4.5 (Concrete `∏_α End(U_α)` Embedding Version):**
If `𝔤₀` admits an injective `δ`-equivariant linear embedding into `∀ α, Module.End K (U α)` where
each finite-dimensional module `U α` has an eigenbasis for `H_U α` with weights in an interval
`[lo α, hi α]` of length `hi α - lo α ≤ d_min - 1`, then for every `i : Fin r` with
`1 ≤ d_min ≤ d i`, `sl2Factor i ≤ LieIdeal.map πH π₀.ker` and `proj_i ∘ πH` maps `ker π₀`
surjectively onto `sl2 K` — with ZERO separate eigenspace-span hypothesis on `𝔤₀`! -/
theorem prop_4_5_lie_weight_obstruction_of_end_embedding
    {𝔤 𝔤₀ : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔤₀] [LieAlgebra K 𝔤₀]
    {r : ℕ} (d_min : ℕ) (d : Fin r → ℕ)
    (hd_min : 1 ≤ d_min) (hd_ge : ∀ i : Fin r, d_min ≤ d i)
    (πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)) (π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀)
    (hπH_surj : Function.Surjective πH) (hπ₀_surj : Function.Surjective π₀)
    (δ_𝔤 : Module.End K 𝔤) (δ₀ : Module.End K 𝔤₀)
    (hδ₀ : ∀ x : 𝔤, π₀ (δ_𝔤 x) = δ₀ (π₀ x))
    (hδH : ∀ (i : Fin r) (x : 𝔤), (πH (δ_𝔤 x)) i = adDiagSl2 (d i) ((πH x) i))
    {Index : Type*} (U : Index → Type*)
    [∀ α, AddCommGroup (U α)] [∀ α, Module K (U α)]
    (ιU : Index → Type*) [∀ α, Fintype (ιU α)] [∀ α, DecidableEq (ιU α)]
    (bU : ∀ α, Module.Basis (ιU α) K (U α))
    (H_U : ∀ α, Module.End K (U α))
    (wt : ∀ α, ιU α → ℤ) (lo hi : Index → ℤ)
    (heig : ∀ α (j : ιU α), H_U α (bU α j) = (wt α j : K) • bU α j)
    (hlo : ∀ α (j : ιU α), lo α ≤ wt α j)
    (hhi : ∀ α (j : ιU α), wt α j ≤ hi α)
    (h_len : ∀ α, hi α - lo α ≤ (d_min : ℤ) - 1)
    (emb : 𝔤₀ →ₗ[K] ∀ α : Index, Module.End K (U α))
    (hemb_inj : Function.Injective emb)
    (hemb_eq : ∀ (u : 𝔤₀) (α : Index), emb (δ₀ u) α = adEnd (H_U α) (emb u α)) :
    ∀ i : Fin r,
      sl2Factor i ≤ LieIdeal.map πH π₀.ker ∧
      Function.Surjective (fun x : π₀.ker => (πH x.1) i) := by
  have _ := hd_min
  let S : Finset ℤ := Finset.Icc (1 - (d_min : ℤ)) ((d_min : ℤ) - 1)
  let ms : List ℤ := S.toList
  have hms_mem : ∀ m : ℤ, 1 - (d_min : ℤ) ≤ m → m ≤ (d_min : ℤ) - 1 → m ∈ ms := by
    intro m h1 h2
    exact Finset.mem_toList.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hP_zero : ∀ u : 𝔤₀, shiftProd δ₀ ms u = 0 := by
    intro u
    apply hemb_inj
    rw [map_zero]
    ext α
    have hcomm_emb : ∀ (L : List ℤ) (v : 𝔤₀),
        emb (shiftProd δ₀ L v) α = shiftProd (adEnd (H_U α)) L (emb v α) := by
      intro L
      induction L with
      | nil => intro v; simp
      | cons a L ih =>
        intro v
        simp only [shiftProd_cons, Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
          Pi.sub_apply, Pi.smul_apply, hemb_eq, ih]
    rw [hcomm_emb ms u]
    have hα := shiftProd_adEnd_eq_zero_of_eigenbasis (bU α) (H_U α) (wt α) (lo α) (hi α)
      d_min ms hms_mem (heig α) (hlo α) (hhi α) (h_len α)
    rw [hα]
    rfl
  intro i
  have hle : sl2Factor i ≤ LieIdeal.map πH π₀.ker := by
    by_contra hnot
    have hzero : ∀ y ∈ LieIdeal.map πH π₀.ker, y i = 0 :=
      (pi_sl2_ideal_factor_dichotomy (LieIdeal.map πH π₀.ker) i).resolve_left hnot
    have hker_le : ∀ x : 𝔤, π₀ x = 0 → (πH x) i = 0 := fun x hx =>
      hzero (πH x) (LieIdeal.mem_map (I := π₀.ker) hx)
    have hwell : ∀ x₁ x₂ : 𝔤, π₀ x₁ = π₀ x₂ → (πH x₁) i = (πH x₂) i := by
      intro x₁ x₂ h
      have h0 := hker_le (x₁ - x₂) (by rw [map_sub, h, sub_self])
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let s : 𝔤₀ → 𝔤 := fun u => Classical.choose (hπ₀_surj u)
    have hs : ∀ u : 𝔤₀, π₀ (s u) = u := fun u => Classical.choose_spec (hπ₀_surj u)
    let ψ : 𝔤₀ →ₗ[K] sl2 K :=
      { toFun := fun u => (πH (s u)) i
        map_add' := fun u v => by
          simpa [map_add] using hwell (s (u + v)) (s u + s v) (by rw [map_add, hs, hs, hs])
        map_smul' := fun c u => by
          simpa [map_smul] using hwell (s (c • u)) (c • s u) (by rw [map_smul, hs, hs]) }
    have hψ_comp : ∀ x : 𝔤, ψ (π₀ x) = (πH x) i := fun x => hwell (s (π₀ x)) x (hs (π₀ x))
    have hψ_surj : Function.Surjective ψ := by
      intro X
      rcases hπH_surj (sl2Inl i X) with ⟨x, hx⟩
      exact ⟨π₀ x, by rw [hψ_comp, hx]; simp⟩
    have hψ_eq : ∀ u : 𝔤₀, ψ (δ₀ u) = adDiagSl2 (d i) (ψ u) := by
      intro u
      rcases hπ₀_surj u with ⟨x, rfl⟩
      rw [← hδ₀ x, hψ_comp, hδH i x, hψ_comp]
    have hψ_prod : ∀ (L : List ℤ) (u : 𝔤₀),
        ψ (shiftProd δ₀ L u) = shiftProd (adDiagSl2 (d i)) L (ψ u) := by
      intro L
      induction L with
      | nil => intro u; simp
      | cons a L ih =>
        intro u
        simp only [shiftProd_cons, Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hψ_eq, ih]
    have hφ_prod : ∀ (L : List ℤ) (X : sl2 K),
        sl2EntryFunctional 1 0 (shiftProd (adDiagSl2 (d i)) L X) =
        (L.map (fun (m : ℤ) => ((d i : ℤ) : K) - (m : K))).prod * sl2EntryFunctional 1 0 X := by
      intro L
      induction L with
      | nil => intro X; simp
      | cons a L ih =>
        intro X
        simp only [shiftProd_cons, Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
          sl2EntryFunctional_10_adDiagSl2, ih, List.map_cons, List.prod_cons, smul_eq_mul]
        ring
    rcases hψ_surj (sl2F K) with ⟨u, hu⟩
    have h0 : sl2EntryFunctional 1 0 (ψ (shiftProd δ₀ ms u)) = 0 := by
      rw [hP_zero u, map_zero, map_zero]
    rw [hψ_prod ms u, hφ_prod ms (ψ u), hu] at h0
    have hF10 : sl2EntryFunctional 1 0 (sl2F K) = 1 := by simp
    rw [hF10, mul_one] at h0
    have hprod_ne : (ms.map (fun (m : ℤ) => ((d i : ℤ) : K) - (m : K))).prod ≠ 0 := by
      intro hprod0
      rcases List.prod_eq_zero_iff.mp hprod0 with hzero_mem
      rcases List.mem_map.mp hzero_mem with ⟨m, hm, hsub⟩
      have hdm : (d i : ℤ) = m := Int.cast_injective (sub_eq_zero.mp hsub)
      have hm_le : m ≤ (d_min : ℤ) - 1 := (Finset.mem_Icc.mp (Finset.mem_toList.mp hm)).2
      have hdi : (d_min : ℤ) ≤ (d i : ℤ) := by exact_mod_cast hd_ge i
      omega
    exact hprod_ne h0
  refine ⟨hle, fun X => ?_⟩
  have hmem : sl2Inl i X ∈ LieIdeal.map πH π₀.ker := hle (sl2Inl_mem_sl2Factor i X)
  have hex := LieIdeal.mem_map_of_surjective hπH_surj hmem
  rcases hex with ⟨x, hxmap⟩
  refine ⟨x, ?_⟩
  have hxi : (πH x.1) i = (sl2Inl i X) i := congrFun hxmap i
  simpa using hxi

end Prop45WeightObstruction

/-! ## 5. Lie-Ideal Rigidity for `K × (Fin r → sl2 K)` (Theorem 6.2) -/

section Thm62IdealRigidity

variable {K : Type*} [Field K] [CharZero K] {r : ℕ}

/-- General Lie-ideal rigidity for `T × (Fin r → sl2 K)` where `T` is any 1-dimensional Lie algebra
(every nonzero `t₀ ∈ T` spans `T` over `K`), e.g. the abelian Tate Lie algebra `Lie(𝔾_m) ≅ K`. -/
theorem thm_6_2_lie_ideal_rigidity_general
    {T : Type*} [LieRing T] [LieAlgebra K T]
    (hT_1d : ∀ t₀ : T, t₀ ≠ 0 → ∀ t : T, ∃ c : K, c • t₀ = t)
    (𝔫 : LieIdeal K (T × (Fin r → sl2 K)))
    (hT : ∃ x ∈ 𝔫, x.1 ≠ 0)
    (hS : ∀ i : Fin r, ∃ x ∈ 𝔫, x.2 i ≠ 0) :
    𝔫 = ⊤ := by
  have hfactor : ∀ (i : Fin r) (X : sl2 K), ((0 : T), sl2Inl i X) ∈ 𝔫 := by
    intro i
    let J : LieIdeal K (sl2 K) :=
      { carrier := { X : sl2 K | ((0 : T), sl2Inl i X) ∈ 𝔫 }
        add_mem' := fun {X Y} hX hY => by
          change ((0 : T), sl2Inl i (X + Y)) ∈ 𝔫
          have h := 𝔫.add_mem hX hY
          simpa [map_add] using h
        zero_mem' := by
          change ((0 : T), sl2Inl i (0 : sl2 K)) ∈ 𝔫
          have h0 : ((0 : T), sl2Inl i (0 : sl2 K)) = 0 := by
            apply Prod.ext <;> simp
          rw [h0]
          exact 𝔫.zero_mem
        smul_mem' := fun c {X} hX => by
          change ((0 : T), sl2Inl i (c • X)) ∈ 𝔫
          have h := 𝔫.smul_mem c hX
          simpa [map_smul] using h
        lie_mem := fun {X Y} hY => by
          change ((0 : T), sl2Inl i ⁅X, Y⁆) ∈ 𝔫
          have h := 𝔫.lie_mem (x := ((0 : T), sl2Inl i X)) hY
          simpa [LieHom.map_lie] using h }
    rcases hS i with ⟨x, hx𝔫, hxi_ne⟩
    rcases sl2_exists_bracket_ne_zero hxi_ne with ⟨Z, hZX_ne⟩
    have hmem : ⁅Z, x.2 i⁆ ∈ J := by
      change ((0 : T), sl2Inl i ⁅Z, x.2 i⁆) ∈ 𝔫
      have hbr : ⁅((0 : T), sl2Inl i Z), x⁆ ∈ 𝔫 := 𝔫.lie_mem hx𝔫
      have heq : ⁅((0 : T), sl2Inl i Z), x⁆ = ((0 : T), sl2Inl i ⁅Z, x.2 i⁆) := by
        apply Prod.ext
        · simp
        · exact bracket_sl2Inl_eq i Z x.2
      rwa [heq] at hbr
    have hJne : J ≠ ⊥ := by
      intro hbot
      exact hZX_ne (by simpa using (hbot ▸ hmem : ⁅Z, x.2 i⁆ ∈ (⊥ : LieIdeal K (sl2 K))))
    have hJtop : J = ⊤ := (sl2_ideal_eq_bot_or_eq_top J).resolve_left hJne
    intro X
    have hXJ : X ∈ J := by rw [hJtop]; trivial
    exact hXJ
  have hS_all : ∀ f : Fin r → sl2 K, ((0 : T), f) ∈ 𝔫 := by
    intro f
    have hf : ((0 : T), f) = ∑ i : Fin r, ((0 : T), sl2Inl i (f i)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp
      · rw [Prod.snd_sum]
        ext j : 1
        simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact 𝔫.sum_mem fun i _ => hfactor i (f i)
  rcases hT with ⟨x, hx𝔫, hx1_ne⟩
  have hx1_mem : (x.1, (0 : Fin r → sl2 K)) ∈ 𝔫 := by
    have hsub := 𝔫.sub_mem hx𝔫 (hS_all x.2)
    have heq : x - ((0 : T), x.2) = (x.1, (0 : Fin r → sl2 K)) := by
      apply Prod.ext <;> simp
    rwa [heq] at hsub
  rw [eq_top_iff]
  intro y _
  rcases hT_1d x.1 hx1_ne y.1 with ⟨c, hc⟩
  have hy1 : (y.1, (0 : Fin r → sl2 K)) ∈ 𝔫 := by
    have h := 𝔫.smul_mem c hx1_mem
    have heq : c • (x.1, (0 : Fin r → sl2 K)) = (y.1, (0 : Fin r → sl2 K)) := by
      apply Prod.ext <;> simp [hc]
    rwa [heq] at h
  have hadd := 𝔫.add_mem hy1 (hS_all y.2)
  have heq : (y.1, (0 : Fin r → sl2 K)) + ((0 : T), y.2) = y := by
    apply Prod.ext <;> simp
  rwa [heq] at hadd

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **Theorem 4 (`thm_6_2_lie_ideal_rigidity`):** Any Lie ideal `𝔫` of `K × (Fin r → sl2 K)`
(where `K` is the abelian Tate Lie algebra `Lie(𝔾_m)` via `LieRing.ofAssociativeRing`) whose
projection to `K` is nonzero and whose projection to every `sl2^{(i)}` is nonzero equals `⊤`. -/
theorem thm_6_2_lie_ideal_rigidity
    (𝔫 : LieIdeal K (K × (Fin r → sl2 K)))
    (hT : ∃ x ∈ 𝔫, x.1 ≠ 0)
    (hS : ∀ i : Fin r, ∃ x ∈ 𝔫, x.2 i ≠ 0) :
    𝔫 = ⊤ :=
  thm_6_2_lie_ideal_rigidity_general
    (fun t₀ ht₀ t => ⟨t * t₀⁻¹, by simp [smul_eq_mul, inv_mul_cancel_right₀ ht₀]⟩)
    𝔫 hT hS

end Thm62IdealRigidity

end NonPeriods

end
