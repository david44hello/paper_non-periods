-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Basis.Defs

import NonPeriods.Deep.D01_DeltaPositivityAndMellin
import NonPeriods.Deep.D02_CMNonvanishingAndViuSosCube
import NonPeriods.Deep.D03_LieSl2IdealSplitting
import NonPeriods.Deep.D11_RightTranslationAndGoursat

/-!
# Palomar Registry Solution Module (`RegistrySolution`)

Provides zero-placeholder proofs for all four standalone pure-Mathlib targets declared in
`RegistryChallenge.lean` by privately importing `NonPeriods.Deep.{D01,D02,D03,D11}` so that
the public import interface matches `RegistryChallenge.lean` identically.
-/

@[expose] public section

open MeasureTheory

namespace NonPeriodsRegistry

/-- Witness that the weight `12` of Ramanujan's modular discriminant `Δ` is positive. -/
theorem deltaWeightPos : (0 : ℤ) < 12 :=
  Int.natCast_pos.mpr (Nat.succ_pos 11)

/-- Proof of Target 1 (`delta_L_real_pos`) via `NonPeriods.delta_L_real_pos`. -/
theorem delta_L_real_pos (s : ℝ) (hs : 0 < s) :
    0 < (ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ)).re ∧
      (ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ)).im = 0 ∧
      ModularForm.L deltaWeightPos CuspForm.discriminant (s : ℂ) ≠ 0 :=
  NonPeriods.delta_L_real_pos s hs

/-- Half-open dyadic cube `∏_i [c_i / 2^k, (c_i + 1) / 2^k)` in `ℝ^D`. -/
def dyadicCube (D k : ℕ) (c : Fin D → ℤ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i =>
    Set.Ico (((c i : ℝ) / (2 : ℝ) ^ k)) (((c i : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Rational translation map `x ↦ x + v` on `ℝ^D`. -/
def ratTranslate {D : ℕ} (v : Fin D → ℚ) : (Fin D → ℝ) → (Fin D → ℝ) :=
  fun x i => x i + (v i : ℝ)

/-- Proof of Target 2 (`viu_sos_cube_subtraction`) via `NonPeriods.viu_sos_cube_subtraction`. -/
theorem viu_sos_cube_subtraction {D : ℕ} {A B : Set (Fin D → ℝ)}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (hA_fr : volume (frontier A) = 0) (hB_fr : volume (frontier B) = 0)
    (hvol : volume B < volume A) :
    ∃ (k : ℕ) (S : Finset (Fin D → ℤ)) (v : (Fin D → ℤ) → (Fin D → ℚ)),
      let U : Set (Fin D → ℝ) := ⋃ c ∈ S, ratTranslate (v c) '' (B ∩ dyadicCube D k c)
      let C : Set (Fin D → ℝ) := A \ U
      (B ⊆ ⋃ c ∈ S, dyadicCube D k c) ∧
      (∀ c ∈ S, ratTranslate (v c) '' (B ∩ dyadicCube D k c) ⊆ A) ∧
      (S : Set (Fin D → ℤ)).PairwiseDisjoint
        (fun c => ratTranslate (v c) '' (B ∩ dyadicCube D k c)) ∧
      C ⊆ A ∧
      MeasurableSet C ∧
      Bornology.IsBounded C ∧
      volume C = volume A - volume B :=
  NonPeriods.viu_sos_cube_subtraction hA_meas hB_meas hA_bdd hB_bdd hA_fr hB_fr hvol

/-- Trace-zero `2 × 2` matrix Lie algebra `𝔰𝔩₂(K)`. -/
abbrev sl2 (K : Type*) [CommRing K] := LieAlgebra.SpecialLinear.sl (Fin 2) K

/-- Pointwise Lie ring structure on the finite product `Fin r → sl2 K`. -/
instance instLieRingSl2Pi (K : Type*) [CommRing K] (r : ℕ) : LieRing (Fin r → sl2 K) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i => add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => lie_add (x i) (y i) (z i)
  lie_self x := funext fun i => lie_self (x i)
  leibniz_lie x y z := funext fun i => leibniz_lie (x i) (y i) (z i)

/-- Pointwise `K`-Lie algebra structure on `Fin r → sl2 K`. -/
instance instLieAlgebraSl2Pi (K : Type*) [CommRing K] (r : ℕ) :
    LieAlgebra K (Fin r → sl2 K) where
  lie_smul c x y := funext fun i => lie_smul c (x i) (y i)

/-- Proof of Target 3 (`ribet_goursat_sl2_dichotomy`) via `NonPeriods.ribet_goursat_sl2_dichotomy`. -/
theorem ribet_goursat_sl2_dichotomy {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (𝔤 : LieSubalgebra K (Fin r → sl2 K))
    (h1 : ∀ i : Fin r, Function.Surjective (fun x : 𝔤 => x.1 i)) :
    𝔤 = ⊤ ∨ ∃ (i j : Fin r), i ≠ j ∧ ∃ θ : sl2 K ≃ₗ⁅K⁆ sl2 K, ∀ x ∈ 𝔤, x j = θ (x i) :=
  NonPeriods.ribet_goursat_sl2_dichotomy 𝔤 h1

/-- Proof of Target 4 (`prop_4_5_lie_weight_obstruction_of_end_embedding`) via `D03`. -/
theorem prop_4_5_lie_weight_obstruction_of_end_embedding
    {K : Type*} [Field K] [CharZero K]
    {𝔤 𝔤₀ : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [LieRing 𝔤₀] [LieAlgebra K 𝔤₀]
    {r : ℕ} (d_min : ℕ) (d : Fin r → ℕ)
    (hd_min : 1 ≤ d_min) (hd_ge : ∀ i : Fin r, d_min ≤ d i)
    (πH : 𝔤 →ₗ⁅K⁆ (Fin r → sl2 K)) (π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀)
    (hπH_surj : Function.Surjective πH) (hπ₀_surj : Function.Surjective π₀)
    (δ_𝔤 : Module.End K 𝔤) (δ₀ : Module.End K 𝔤₀)
    (hδ₀ : ∀ x : 𝔤, π₀ (δ_𝔤 x) = δ₀ (π₀ x))
    (hδH : ∀ (i : Fin r) (x : 𝔤),
      ((πH (δ_𝔤 x)) i).val =
        Matrix.diagonal ![0, (d i : K)] * ((πH x) i).val -
        ((πH x) i).val * Matrix.diagonal ![0, (d i : K)])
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
    (hemb_eq : ∀ (u : 𝔤₀) (α : Index),
      emb (δ₀ u) α = (H_U α).comp (emb u α) - (emb u α).comp (H_U α)) :
    ∀ i : Fin r,
      (∀ x : Fin r → sl2 K, (∀ j : Fin r, j ≠ i → x j = 0) → x ∈ LieIdeal.map πH π₀.ker) ∧
      Function.Surjective (fun x : π₀.ker => (πH x.1) i) := by
  have hmain :=
    NonPeriods.prop_4_5_lie_weight_obstruction_of_end_embedding
      d_min d hd_min hd_ge πH π₀ hπH_surj hπ₀_surj δ_𝔤 δ₀ hδ₀
      (fun i x => Subtype.ext (hδH i x))
      U ιU bU H_U wt lo hi heig hlo hhi h_len emb hemb_inj hemb_eq
  intro i
  exact ⟨fun x hx => (hmain i).1 hx, (hmain i).2⟩

end NonPeriodsRegistry
