-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Analytic Nonvanishing via the 3-4-1 Pole Contradiction and Dyadic Cube Subtraction

Proves unconditionally in pure Mathlib:
1. `cm_d2_nonvanishing_from_3_4_1` (and its complex-valued form
   `cm_d2_nonvanishing_from_3_4_1_complex`): If `ζ, L₁, L₂` satisfy the `3-4-1`
   inequality `1 ≤ ζ(s)^3 |L₁(s)|^4 |L₂(s)|` on `(1, 2)` with `ζ(s) ≥ 0`,
   `(s - 1) ζ(s) ≤ C₁` (simple pole), `|L₂(s)| ≤ C₂` (boundedness), and
   `|L₁(s)| ≤ C₃ (s - 1)` (vanishing at `s = 1`), then `False`.
2. `viu_sos_cube_subtraction`: For any two bounded measurable sets `A, B ⊂ ℝ^D`
   with `volume B < volume A` and `volume (frontier A) = 0`, `volume (frontier B) = 0`,
   there exist a dyadic scale `k : ℕ`, a finite family `S` of half-open dyadic cubes
   covering `B`, and rational translation vectors `v c : Fin D → ℚ` sending each piece
   `B ∩ Q_k(c)` disjointly into `A` such that the remaining bounded measurable set
   `C = A \ ⋃_{c ∈ S} (B ∩ Q_k(c) + v c) ⊆ A` has exact volume `volume A - volume B`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped BigOperators ENNReal

namespace NonPeriods

/-! ## 1. Analytic `3-4-1` Pole Contradiction for Nonvanishing at `s = 1` -/

/-- Pure real-analysis `3-4-1` pole-order contradiction:
a simple pole of `ζ` of order `1` cubed (`(s - 1)^{-3}`) cannot balance a zero of
`L₁` of order `1` raised to the 4th power (`(s - 1)^4`) times a bounded factor `L₂`. -/
theorem cm_d2_nonvanishing_from_3_4_1 (ζ L₁ L₂ : ℝ → ℝ)
    (hζ_nonneg : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ ζ s)
    (h341 : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ (ζ s) ^ 3 * |L₁ s| ^ 4 * |L₂ s|)
    (hζ_pole : ∃ C₁ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, (s - 1) * ζ s ≤ C₁)
    (hL₂_bdd : ∃ C₂ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, |L₂ s| ≤ C₂)
    (hL₁_zero : ∃ C₃ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, |L₁ s| ≤ C₃ * (s - 1)) :
    False := by
  rcases hζ_pole with ⟨C₁, hC₁, hζ_le⟩
  rcases hL₂_bdd with ⟨C₂, hC₂, hL₂_le⟩
  rcases hL₁_zero with ⟨C₃, hC₃, hL₁_le⟩
  set M : ℝ := C₁ ^ 3 * C₃ ^ 4 * C₂
  have hM : 0 < M := by positivity
  set δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_M : δ ≤ 1 / (2 * M) := min_le_right _ _
  set s : ℝ := 1 + δ
  have hs_mem : s ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hs_sub : s - 1 = δ := by ring
  have hζ_s_nonneg : 0 ≤ ζ s := hζ_nonneg s hs_mem
  have hζ_bound : ζ s ≤ C₁ / δ := by
    have h1 := hζ_le s hs_mem
    rw [hs_sub] at h1
    exact (le_div_iff₀' hδ_pos).mpr h1
  have hζ_pow : (ζ s) ^ 3 ≤ (C₁ / δ) ^ 3 :=
    pow_le_pow_left₀ hζ_s_nonneg hζ_bound 3
  have hL₁_bound : |L₁ s| ≤ C₃ * δ := by
    simpa [hs_sub] using hL₁_le s hs_mem
  have hL₁_pow : |L₁ s| ^ 4 ≤ (C₃ * δ) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) hL₁_bound 4
  have hL₂_bound : |L₂ s| ≤ C₂ := hL₂_le s hs_mem
  have hprod1 : (ζ s) ^ 3 * |L₁ s| ^ 4 ≤ (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 :=
    mul_le_mul hζ_pow hL₁_pow (pow_nonneg (abs_nonneg _) 4) (by positivity)
  have hprod2 : (ζ s) ^ 3 * |L₁ s| ^ 4 * |L₂ s| ≤ (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 * C₂ :=
    mul_le_mul hprod1 hL₂_bound (abs_nonneg _) (by positivity)
  have hsimp : (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 * C₂ = M * δ := by
    simp only [M]
    field_simp [hδ_pos.ne']
  have hMδ_le : M * δ ≤ 1 / 2 := by
    calc
      M * δ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hδ_le_M hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  have h1 : (1 : ℝ) ≤ (ζ s) ^ 3 * |L₁ s| ^ 4 * |L₂ s| := h341 s hs_mem
  linarith

/-- Complex-valued wrapper of `cm_d2_nonvanishing_from_3_4_1`. -/
theorem cm_d2_nonvanishing_from_3_4_1_complex (ζ : ℝ → ℝ) (L₁ L₂ : ℝ → ℂ)
    (hζ_nonneg : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ ζ s)
    (h341 : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 * ‖L₂ s‖)
    (hζ_pole : ∃ C₁ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, (s - 1) * ζ s ≤ C₁)
    (hL₂_bdd : ∃ C₂ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, ‖L₂ s‖ ≤ C₂)
    (hL₁_zero : ∃ C₃ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, ‖L₁ s‖ ≤ C₃ * (s - 1)) :
    False := by
  refine cm_d2_nonvanishing_from_3_4_1 ζ (fun s => ‖L₁ s‖) (fun s => ‖L₂ s‖) hζ_nonneg ?_ hζ_pole ?_ ?_
  · intro s hs
    simpa [abs_of_nonneg (norm_nonneg _)] using h341 s hs
  · rcases hL₂_bdd with ⟨C₂, hC₂, h⟩
    exact ⟨C₂, hC₂, fun s hs => by simpa [abs_of_nonneg (norm_nonneg _)] using h s hs⟩
  · rcases hL₁_zero with ⟨C₃, hC₃, h⟩
    exact ⟨C₃, hC₃, fun s hs => by simpa [abs_of_nonneg (norm_nonneg _)] using h s hs⟩

/-- Endpoint nonvanishing at `s = 1`: if `L₁ : ℝ → ℂ` is differentiable at `1` (`HasDerivAt`)
and satisfies the `3-4-1` bound on `(1, 2)` with simple-pole `ζ` and bounded `L₂`, then
`L₁ 1 ≠ 0` directly (deriving the first-order vanishing bound `‖L₁ s‖ ≤ C₃ (s - 1)` near `1⁺`
from `L₁ 1 = 0` and differentiability at `1`). -/
theorem cm_d2_nonvanishing_at_one (ζ : ℝ → ℝ) (L₁ L₂ : ℝ → ℂ) (c : ℂ)
    (hdiff : HasDerivAt L₁ c 1)
    (hζ_nonneg : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ ζ s)
    (h341 : ∀ s ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 * ‖L₂ s‖)
    (hζ_pole : ∃ C₁ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, (s - 1) * ζ s ≤ C₁)
    (hL₂_bdd : ∃ C₂ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) 2, ‖L₂ s‖ ≤ C₂) :
    L₁ 1 ≠ 0 := by
  intro hzero
  have hlo := hdiff.isLittleO
  have h1 : ∀ᶠ s in nhds (1 : ℝ), ‖L₁ s - L₁ 1 - (s - 1) • c‖ ≤ 1 * ‖s - 1‖ :=
    hlo.bound (by norm_num : (0 : ℝ) < 1)
  rw [Metric.eventually_nhds_iff] at h1
  rcases h1 with ⟨ε, hε, hball⟩
  rcases hζ_pole with ⟨C₁, hC₁, hζ_le⟩
  rcases hL₂_bdd with ⟨C₂, hC₂, hL₂_le⟩
  set C₃ : ℝ := ‖c‖ + 1
  have hC₃ : 0 < C₃ := by positivity
  set M : ℝ := C₁ ^ 3 * C₃ ^ 4 * C₂
  have hM : 0 < M := by positivity
  set δ : ℝ := min (min (1 / 2 : ℝ) (ε / 2)) (1 / (2 * M))
  have hδ_pos : 0 < δ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_eps : δ < ε := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδ_le_M : δ ≤ 1 / (2 * M) := min_le_right _ _
  set s : ℝ := 1 + δ
  have hs_mem : s ∈ Set.Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hs_sub : s - 1 = δ := by ring
  have hs_dist : dist s 1 < ε := by
    rw [Real.dist_eq, hs_sub, abs_of_pos hδ_pos]
    exact hδ_lt_eps
  have happrox := hball hs_dist
  rw [hzero, sub_zero, one_mul, hs_sub, Real.norm_eq_abs, abs_of_pos hδ_pos] at happrox
  have hL₁_bound : ‖L₁ s‖ ≤ C₃ * δ := by
    have htri : ‖L₁ s‖ ≤ ‖δ • c‖ + ‖L₁ s - δ • c‖ := norm_le_insert' (L₁ s) (δ • c)
    have hsm : ‖δ • c‖ = δ * ‖c‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    linarith
  have hζ_s_nonneg : 0 ≤ ζ s := hζ_nonneg s hs_mem
  have hζ_bound : ζ s ≤ C₁ / δ := by
    have h := hζ_le s hs_mem
    rw [hs_sub] at h
    exact (le_div_iff₀' hδ_pos).mpr h
  have hζ_pow : (ζ s) ^ 3 ≤ (C₁ / δ) ^ 3 := pow_le_pow_left₀ hζ_s_nonneg hζ_bound 3
  have hL₁_pow : ‖L₁ s‖ ^ 4 ≤ (C₃ * δ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hL₁_bound 4
  have hL₂_bound : ‖L₂ s‖ ≤ C₂ := hL₂_le s hs_mem
  have hprod1 : (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 ≤ (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 :=
    mul_le_mul hζ_pow hL₁_pow (pow_nonneg (norm_nonneg _) 4) (by positivity)
  have hprod2 : (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 * ‖L₂ s‖ ≤ (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 * C₂ :=
    mul_le_mul hprod1 hL₂_bound (norm_nonneg _) (by positivity)
  have hsimp : (C₁ / δ) ^ 3 * (C₃ * δ) ^ 4 * C₂ = M * δ := by
    simp only [M]
    field_simp [hδ_pos.ne']
  have hMδ_le : M * δ ≤ 1 / 2 := by
    calc
      M * δ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hδ_le_M hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  have hge1 : (1 : ℝ) ≤ (ζ s) ^ 3 * ‖L₁ s‖ ^ 4 * ‖L₂ s‖ := h341 s hs_mem
  linarith

/-! ## 2. Dyadic Cube Subtraction in `ℝ^D` -/

/-- Half-open dyadic cube `∏ i, [c i / 2^k, (c i + 1) / 2^k)` in `ℝ^D`. -/
def dyadicCube (D k : ℕ) (c : Fin D → ℤ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i =>
    Set.Ico (((c i : ℝ) / (2 : ℝ) ^ k)) (((c i : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Unique dyadic cell index `i ↦ ⌊x i * 2^k⌋` of a point `x ∈ ℝ^D` at scale `k`. -/
noncomputable def dyadicIndex (D k : ℕ) (x : Fin D → ℝ) : Fin D → ℤ :=
  fun i => ⌊x i * (2 : ℝ) ^ k⌋

/-- Rational translation map `x ↦ x + v` on `ℝ^D`. -/
def ratTranslate {D : ℕ} (v : Fin D → ℚ) : (Fin D → ℝ) → (Fin D → ℝ) :=
  fun x i => x i + (v i : ℝ)

private lemma mem_dyadicCube_iff_dyadicIndex_eq {D k : ℕ} {c : Fin D → ℤ} {x : Fin D → ℝ} :
    x ∈ dyadicCube D k c ↔ dyadicIndex D k x = c := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [dyadicCube, dyadicIndex, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico,
    funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_iff₀ h2k).mp h1, (lt_div_iff₀ h2k).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(div_le_iff₀ h2k).mpr h1, (lt_div_iff₀ h2k).mpr h2⟩

private lemma mem_dyadicCube_self (D k : ℕ) (x : Fin D → ℝ) :
    x ∈ dyadicCube D k (dyadicIndex D k x) :=
  mem_dyadicCube_iff_dyadicIndex_eq.mpr rfl

private lemma dyadicCube_nonempty (D k : ℕ) (c : Fin D → ℤ) :
    (dyadicCube D k c).Nonempty := by
  refine ⟨fun i => (c i : ℝ) / (2 : ℝ) ^ k, ?_⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico]
  intro i
  refine ⟨le_rfl, ?_⟩
  exact div_lt_div_of_pos_right (by linarith) h2k

private lemma dyadicCube_measurable (D k : ℕ) (c : Fin D → ℤ) :
    MeasurableSet (dyadicCube D k c) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma dyadicCube_pairwiseDisjoint (D k : ℕ) {c₁ c₂ : Fin D → ℤ} (hne : c₁ ≠ c₂) :
    Disjoint (dyadicCube D k c₁) (dyadicCube D k c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := mem_dyadicCube_iff_dyadicIndex_eq.mp hx₁
  have h2 := mem_dyadicCube_iff_dyadicIndex_eq.mp hx₂
  exact hne (h1.symm.trans h2)

private lemma volume_dyadicCube (D k : ℕ) (c : Fin D → ℤ) :
    volume (dyadicCube D k c) = (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  simp only [dyadicCube, MeasureTheory.volume_pi_pi, Real.volume_Ico]
  have hsub : ∀ i : Fin D, ((c i : ℝ) + 1) / (2 : ℝ) ^ k - (c i : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    intro i
    field_simp [h2k.ne']
    ring
  simp [hsub]

private lemma dyadicCube_succ_subset (D k : ℕ) (x : Fin D → ℝ) :
    dyadicCube D (k + 1) (dyadicIndex D (k + 1) x) ⊆ dyadicCube D k (dyadicIndex D k x) := by
  intro y hy
  rw [mem_dyadicCube_iff_dyadicIndex_eq] at hy
  have hx1 := mem_dyadicCube_self D (k + 1) x
  have hx0 := mem_dyadicCube_self D k x
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hx1 hx0 ⊢
  intro i
  set m : ℤ := dyadicIndex D k x i
  set n : ℤ := dyadicIndex D (k + 1) x i
  have hm_le : (m : ℝ) ≤ x i * (2 : ℝ) ^ k := (div_le_iff₀ h2k).mp (hx0 i).1
  have hm_lt : x i * (2 : ℝ) ^ k < (m : ℝ) + 1 := (lt_div_iff₀ h2k).mp (hx0 i).2
  have hn_le : (n : ℝ) ≤ x i * (2 : ℝ) ^ (k + 1) := (div_le_iff₀ h2k1).mp (hx1 i).1
  have hn_lt : x i * (2 : ℝ) ^ (k + 1) < (n : ℝ) + 1 := (lt_div_iff₀ h2k1).mp (hx1 i).2
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
  rw [hpow] at hn_le hn_lt
  have h2m_lt : (2 * m : ℤ) < n + 1 := by
    have : ((2 * m : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hn_lt_2m2 : n < 2 * m + 2 := by
    have : (n : ℝ) < ((2 * m + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have h2m_le_n : (2 * m : ℤ) ≤ n := Int.lt_add_one_iff.mp h2m_lt
  have hn1_le_2m2 : n + 1 ≤ 2 * m + 2 := Int.add_one_le_iff.mpr hn_lt_2m2
  have hy_mem := mem_dyadicCube_iff_dyadicIndex_eq.mpr hy
  simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hy_mem
  have hy1 : (n : ℝ) / (2 : ℝ) ^ (k + 1) ≤ y i := (hy_mem i).1
  have hy2 : y i < ((n : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := (hy_mem i).2
  have h2m_le_nR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m_le_n
  have hn1_le_2m2R : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    have : ((n + 1 : ℤ) : ℝ) ≤ ((2 * m + 2 : ℤ) : ℝ) := by exact_mod_cast hn1_le_2m2
    push_cast at this
    linarith
  constructor
  · have hleft : (m : ℝ) / (2 : ℝ) ^ k ≤ (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [hpow, div_le_div_iff₀ h2k (by positivity)]
      nlinarith
    exact hleft.trans hy1
  · have hright : ((n : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
      rw [hpow, div_le_div_iff₀ (by positivity) h2k]
      nlinarith
    exact hy2.trans_le hright

private lemma dist_lt_of_mem_same_dyadicCube {D k : ℕ} {c : Fin D → ℤ} {x y : Fin D → ℝ}
    (hx : x ∈ dyadicCube D k c) (hy : y ∈ dyadicCube D k c) :
    dist x y < ((2 : ℝ) ^ k)⁻¹ := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dist_pi_lt_iff (inv_pos.mpr h2k)]
  intro i
  simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hx hy
  rw [Real.dist_eq, abs_lt]
  have hdiff : ((c i : ℝ) + 1) / (2 : ℝ) ^ k - (c i : ℝ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by
    field_simp [h2k.ne']
    ring
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

private lemma ratTranslate_dyadicCube {D k : ℕ} (c₁ c₂ : Fin D → ℤ) :
    let v : Fin D → ℚ := fun i => ((c₂ i - c₁ i : ℤ) : ℚ) / (2 : ℚ) ^ k
    ratTranslate v '' dyadicCube D k c₁ = dyadicCube D k c₂ := by
  intro v
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hv_cast : ∀ i : Fin D, (v i : ℝ) = ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k := by
    intro i
    simp [v]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico, ratTranslate] at hx ⊢
    intro i
    rw [hv_cast i]
    have h1 : (c₁ i : ℝ) / (2 : ℝ) ^ k + ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
        (c₂ i : ℝ) / (2 : ℝ) ^ k := by
      field_simp [h2k.ne']; ring
    have h2 : ((c₁ i : ℝ) + 1) / (2 : ℝ) ^ k + ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
        ((c₂ i : ℝ) + 1) / (2 : ℝ) ^ k := by
      field_simp [h2k.ne']; ring
    constructor <;> linarith [(hx i).1, (hx i).2]
  · intro hy
    refine ⟨fun i => y i - (v i : ℝ), ?_, ?_⟩
    · simp only [dyadicCube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico] at hy ⊢
      intro i
      rw [hv_cast i]
      have h1 : (c₂ i : ℝ) / (2 : ℝ) ^ k - ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
          (c₁ i : ℝ) / (2 : ℝ) ^ k := by
        field_simp [h2k.ne']; ring
      have h2 : ((c₂ i : ℝ) + 1) / (2 : ℝ) ^ k - ((c₂ i : ℝ) - (c₁ i : ℝ)) / (2 : ℝ) ^ k =
          ((c₁ i : ℝ) + 1) / (2 : ℝ) ^ k := by
        field_simp [h2k.ne']; ring
      constructor <;> linarith [(hy i).1, (hy i).2]
    · ext i
      simp [ratTranslate]

private lemma ratTranslate_eq_add_right {D : ℕ} (v : Fin D → ℚ) :
    ratTranslate v = fun x : Fin D → ℝ => x + fun i => (v i : ℝ) := by
  ext x i
  rfl

private lemma measurableSet_ratTranslate_image {D : ℕ} (v : Fin D → ℚ) {E : Set (Fin D → ℝ)}
    (hE : MeasurableSet E) :
    MeasurableSet (ratTranslate v '' E) := by
  rw [ratTranslate_eq_add_right]
  exact (MeasurableEquiv.addRight (fun i => (v i : ℝ))).measurableSet_image.mpr hE

private lemma volume_ratTranslate_image {D : ℕ} (v : Fin D → ℚ) (E : Set (Fin D → ℝ)) :
    volume (ratTranslate v '' E) = volume E := by
  rw [ratTranslate_eq_add_right]
  let w : Fin D → ℝ := fun i => (v i : ℝ)
  have himg : (fun x : Fin D → ℝ => x + w) '' E = (fun x : Fin D → ℝ => x + (-w)) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨y + (-w), hy, by simp⟩
  rw [himg]
  exact MeasureTheory.measure_preimage_add_right volume (-w) E

private lemma finite_cubes_meeting_bounded {D k : ℕ} {S : Set (Fin D → ℝ)}
    (hS : Bornology.IsBounded S) :
    {c : Fin D → ℤ | (dyadicCube D k c ∩ S).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : Fin D → ℝ)
  set N : ℤ := ⌈max R 0 * (2 : ℝ) ^ k⌉ + 1
  have hsub : {c : Fin D → ℤ | (dyadicCube D k c ∩ S).Nonempty} ⊆
      Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N) := by
    intro c ⟨x, hxQ, hxS⟩ i _
    have hxball : x ∈ Metric.closedBall (0 : Fin D → ℝ) R := hR hxS
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxball
    have hR0 : 0 ≤ max R 0 := le_max_right R 0
    have hxi : |x i| ≤ max R 0 := by
      have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hnorm.trans (le_max_left R 0))
    have hc_eq : dyadicIndex D k x = c := mem_dyadicCube_iff_dyadicIndex_eq.mp hxQ
    have hci : c i = ⌊x i * (2 : ℝ) ^ k⌋ := (congrFun hc_eq i).symm
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul_le : x i * (2 : ℝ) ^ k ≤ max R 0 * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (le_of_abs_le hxi) h2k.le
    have hmul_ge : -(max R 0 * (2 : ℝ) ^ k) ≤ x i * (2 : ℝ) ^ k := by
      have : -(max R 0) ≤ x i := neg_le_of_abs_le hxi
      nlinarith
    have hceil : max R 0 * (2 : ℝ) ^ k ≤ (⌈max R 0 * (2 : ℝ) ^ k⌉ : ℝ) := Int.le_ceil _
    rw [hci]
    refine ⟨?_, ?_⟩
    · have hlt : ((-N : ℤ) : ℝ) ≤ x i * (2 : ℝ) ^ k - 1 := by
        simp only [N]
        push_cast
        linarith
      have hfl : (x i * (2 : ℝ) ^ k - 1 : ℝ) < (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) := Int.sub_one_lt_floor _
      have : ((-N : ℤ) : ℝ) < (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) := hlt.trans_lt hfl
      exact_mod_cast this.le
    · have hfl : (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) ≤ x i * (2 : ℝ) ^ k := Int.floor_le _
      have : (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) ≤ (N : ℝ) := by
        simp only [N]
        push_cast
        linarith
      exact_mod_cast this
  have hfin_box : (Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N)).Finite := by
    have hrange : Set.pi Set.univ (fun _ : Fin D => Set.Icc (-N) N) ⊆
        Set.range (fun f : Fin D → ↥(Finset.Icc (-N) N) => fun i => (f i).1) := by
      intro c hc
      refine ⟨fun i => ⟨c i, Finset.mem_Icc.mpr (hc i (Set.mem_univ i))⟩, ?_⟩
      rfl
    exact (Set.finite_range _).subset hrange
  exact hfin_box.subset hsub

private lemma finite_cubes_subset_bounded {D k : ℕ} {S : Set (Fin D → ℝ)}
    (hS : Bornology.IsBounded S) :
    {c : Fin D → ℤ | dyadicCube D k c ⊆ S}.Finite := by
  refine (finite_cubes_meeting_bounded (k := k) hS).subset ?_
  intro c hc
  obtain ⟨x, hx⟩ := dyadicCube_nonempty D k c
  exact ⟨x, hx, hc hx⟩

private lemma volume_interior_eq_of_frontier_zero {D : ℕ} {A : Set (Fin D → ℝ)}
    (hA_fr : volume (frontier A) = 0) :
    volume (interior A) = volume A := by
  apply le_antisymm (measure_mono interior_subset)
  have hsub : A ⊆ interior A ∪ frontier A := by
    intro x hx
    by_cases h : x ∈ interior A
    · exact Or.inl h
    · exact Or.inr ⟨subset_closure hx, h⟩
  calc
    volume A ≤ volume (interior A ∪ frontier A) := measure_mono hsub
    _ ≤ volume (interior A) + volume (frontier A) := measure_union_le _ _
    _ = volume (interior A) := by simp [hA_fr]

private lemma volume_closure_eq_of_frontier_zero {D : ℕ} {B : Set (Fin D → ℝ)}
    (hB_fr : volume (frontier B) = 0) :
    volume (closure B) = volume B := by
  apply le_antisymm _ (measure_mono subset_closure)
  have hsub : closure B ⊆ B ∪ frontier B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hInt => h (interior_subset hInt)⟩
  calc
    volume (closure B) ≤ volume (B ∪ frontier B) := measure_mono hsub
    _ ≤ volume B + volume (frontier B) := measure_union_le _ _
    _ = volume B := by simp [hB_fr]

/-- Viu-Sos dyadic cube subtraction in `ℝ^D`:
given bounded measurable sets `A, B ⊂ ℝ^D` with `volume B < volume A` and null frontiers,
there exist a dyadic scale `k`, a finite family `S` of dyadic cubes covering `B`, and
rational translations `v c : Fin D → ℚ` mapping each piece `B ∩ Q_k(c)` disjointly
into `A`, so that removing their union `U` from `A` yields a bounded measurable set
`C = A \ U ⊆ A` with `volume C = volume A - volume B`. -/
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
      volume C = volume A - volume B := by
  let innerIdx : ℕ → Finset (Fin D → ℤ) := fun k =>
    (finite_cubes_subset_bounded (k := k) hA_bdd).toFinset
  let outerIdx : ℕ → Finset (Fin D → ℤ) := fun k =>
    (finite_cubes_meeting_bounded (k := k) hB_bdd).toFinset
  let innerSet : ℕ → Set (Fin D → ℝ) := fun k =>
    ⋃ c ∈ innerIdx k, dyadicCube D k c
  let outerSet : ℕ → Set (Fin D → ℝ) := fun k =>
    ⋃ c ∈ outerIdx k, dyadicCube D k c
  have hinner_mem : ∀ k c, c ∈ innerIdx k ↔ dyadicCube D k c ⊆ A := by
    intro k c
    simp [innerIdx]
  have houter_mem : ∀ k c, c ∈ outerIdx k ↔ (dyadicCube D k c ∩ B).Nonempty := by
    intro k c
    simp [outerIdx]
  have hinner_mono : Monotone innerSet := by
    refine monotone_nat_of_le_succ fun k x hx => ?_
    simp only [innerSet, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨c, hc, hxQ⟩
    have hc_eq : dyadicIndex D k x = c := mem_dyadicCube_iff_dyadicIndex_eq.mp hxQ
    refine ⟨dyadicIndex D (k + 1) x, ?_, mem_dyadicCube_self D (k + 1) x⟩
    rw [hinner_mem]
    have hsub : dyadicCube D (k + 1) (dyadicIndex D (k + 1) x) ⊆ dyadicCube D k c := by
      simpa [hc_eq] using dyadicCube_succ_subset D k x
    exact hsub.trans ((hinner_mem k c).mp hc)
  have houter_anti : Antitone outerSet := by
    refine antitone_nat_of_succ_le fun k x hx => ?_
    simp only [outerSet, Set.mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨c, hc, hxQ⟩
    have hc_eq : dyadicIndex D (k + 1) x = c := mem_dyadicCube_iff_dyadicIndex_eq.mp hxQ
    refine ⟨dyadicIndex D k x, ?_, mem_dyadicCube_self D k x⟩
    rw [houter_mem]
    have hsub : dyadicCube D (k + 1) c ⊆ dyadicCube D k (dyadicIndex D k x) := by
      simpa [hc_eq] using dyadicCube_succ_subset D k x
    obtain ⟨b, hbQ, hbB⟩ := (houter_mem (k + 1) c).mp hc
    exact ⟨b, hsub hbQ, hbB⟩
  have hinner_cover : interior A ⊆ ⋃ k : ℕ, innerSet k := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : ((2 : ℝ) ^ k)⁻¹ < ε := by
      simpa [one_div, inv_pow] using hk
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simp only [innerSet, Set.mem_iUnion, exists_prop]
    refine ⟨dyadicIndex D k x, ?_, mem_dyadicCube_self D k x⟩
    rw [hinner_mem]
    intro y hy
    have hdist : dist y x < ε :=
      (dist_lt_of_mem_same_dyadicCube hy (mem_dyadicCube_self D k x)).trans hk'
    exact interior_subset (hball (Metric.mem_ball.mpr hdist))
  have houter_inter : ⋂ k : ℕ, outerSet k ⊆ closure B := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hk' : ((2 : ℝ) ^ k)⁻¹ < ε := by
      simpa [one_div, inv_pow] using hk
    have hxk := Set.mem_iInter.mp hx k
    simp only [outerSet, Set.mem_iUnion, exists_prop] at hxk
    rcases hxk with ⟨c, hc, hxQ⟩
    obtain ⟨y, hyQ, hyB⟩ := (houter_mem k c).mp hc
    exact ⟨y, hyB, (dist_lt_of_mem_same_dyadicCube hxQ hyQ).trans hk'⟩
  have houter_meas : ∀ k, MeasurableSet (outerSet k) := fun k =>
    Finset.measurableSet_biUnion _ fun c _ => dyadicCube_measurable D k c
  have houter_vol : ∀ k, volume (outerSet k) =
      (outerIdx k).card * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
    intro k
    rw [MeasureTheory.measure_biUnion_finset
      (fun c₁ _ c₂ _ hne => dyadicCube_pairwiseDisjoint D k hne)
      (fun c _ => dyadicCube_measurable D k c)]
    simp [volume_dyadicCube]
  have hinner_vol : ∀ k, volume (innerSet k) =
      (innerIdx k).card * (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D := by
    intro k
    rw [MeasureTheory.measure_biUnion_finset
      (fun c₁ _ c₂ _ hne => dyadicCube_pairwiseDisjoint D k hne)
      (fun c _ => dyadicCube_measurable D k c)]
    simp [volume_dyadicCube]
  have hsup_ge : volume A ≤ ⨆ k : ℕ, volume (innerSet k) := by
    rw [← hinner_mono.measure_iUnion, ← volume_interior_eq_of_frontier_zero hA_fr]
    exact measure_mono hinner_cover
  have hinf_le : ⨅ k : ℕ, volume (outerSet k) ≤ volume B := by
    have h0_ne_top : volume (outerSet 0) ≠ ⊤ := by
      rw [houter_vol 0]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    rw [← houter_anti.measure_iInter (fun k => (houter_meas k).nullMeasurableSet) ⟨0, h0_ne_top⟩,
      ← volume_closure_eq_of_frontier_zero hB_fr]
    exact measure_mono houter_inter
  obtain ⟨m, hm1, hm2⟩ := exists_between hvol
  have hk1_ex : ∃ k₁ : ℕ, volume (outerSet k₁) < m :=
    iInf_lt_iff.mp (hinf_le.trans_lt hm1)
  have hk2_ex : ∃ k₂ : ℕ, m < volume (innerSet k₂) :=
    lt_iSup_iff.mp (hm2.trans_le hsup_ge)
  rcases hk1_ex with ⟨k₁, hk₁⟩
  rcases hk2_ex with ⟨k₂, hk₂⟩
  set k : ℕ := max k₁ k₂
  have hvol_lt : volume (outerSet k) < volume (innerSet k) := by
    calc
      volume (outerSet k) ≤ volume (outerSet k₁) := measure_mono (houter_anti (le_max_left k₁ k₂))
      _ < m := hk₁
      _ < volume (innerSet k₂) := hk₂
      _ ≤ volume (innerSet k) := measure_mono (hinner_mono (le_max_right k₁ k₂))
  have hcard_le : (outerIdx k).card ≤ (innerIdx k).card := by
    rw [houter_vol k, hinner_vol k] at hvol_lt
    set q : ℝ≥0∞ := (ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹) ^ D
    have hnat_lt : ((outerIdx k).card : ℝ≥0∞) < ((innerIdx k).card : ℝ≥0∞) := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right hge zero_le) hvol_lt
    exact le_of_lt (Nat.cast_lt.mp hnat_lt)
  have hφ_nonempty : Nonempty (↥(outerIdx k) ↪ ↥(innerIdx k)) := by
    have e1 := Fintype.equivFin ↥(outerIdx k)
    have e2 := Fintype.equivFin ↥(innerIdx k)
    have hle : Fintype.card ↥(outerIdx k) ≤ Fintype.card ↥(innerIdx k) := by
      simpa using hcard_le
    exact ⟨e1.toEmbedding.trans ((Fin.castLEEmb hle).trans e2.symm.toEmbedding)⟩
  obtain ⟨φ⟩ := hφ_nonempty
  classical
  let target : (Fin D → ℤ) → (Fin D → ℤ) := fun c =>
    if hc : c ∈ outerIdx k then (φ ⟨c, hc⟩).1 else c
  let v : (Fin D → ℤ) → (Fin D → ℚ) := fun c i =>
    ((target c i - c i : ℤ) : ℚ) / (2 : ℚ) ^ k
  refine ⟨k, outerIdx k, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- B ⊆ ⋃ c ∈ outerIdx k, dyadicCube D k c
    intro x hx
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨dyadicIndex D k x, ?_, mem_dyadicCube_self D k x⟩
    rw [houter_mem]
    exact ⟨x, mem_dyadicCube_self D k x, hx⟩
  · -- ∀ c ∈ outerIdx k, ratTranslate (v c) '' (B ∩ dyadicCube D k c) ⊆ A
    intro c hc
    have htarget_eq : target c = (φ ⟨c, hc⟩).1 := by simp [target, hc]
    have hv_eq : v c = fun i => (((φ ⟨c, hc⟩).1 i - c i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
      ext i; simp [v, htarget_eq]
    have himg_cube : ratTranslate (v c) '' dyadicCube D k c = dyadicCube D k (φ ⟨c, hc⟩).1 := by
      rw [hv_eq]
      exact ratTranslate_dyadicCube c (φ ⟨c, hc⟩).1
    have hsub1 : ratTranslate (v c) '' (B ∩ dyadicCube D k c) ⊆
        ratTranslate (v c) '' dyadicCube D k c :=
      Set.image_mono Set.inter_subset_right
    have hsub2 : dyadicCube D k (φ ⟨c, hc⟩).1 ⊆ A :=
      (hinner_mem k _).mp (φ ⟨c, hc⟩).2
    exact hsub1.trans (himg_cube ▸ hsub2)
  · -- Pairwise disjointness of translated pieces
    intro c₁ hc₁ c₂ hc₂ hne
    have hc₁' : c₁ ∈ outerIdx k := hc₁
    have hc₂' : c₂ ∈ outerIdx k := hc₂
    have hφ_ne : (φ ⟨c₁, hc₁'⟩).1 ≠ (φ ⟨c₂, hc₂'⟩).1 := by
      intro heq
      have hsub : (⟨c₁, hc₁'⟩ : ↥(outerIdx k)) = ⟨c₂, hc₂'⟩ :=
        φ.injective (Subtype.ext heq)
      exact hne (congrArg Subtype.val hsub)
    have himg1 : ratTranslate (v c₁) '' (B ∩ dyadicCube D k c₁) ⊆ dyadicCube D k (φ ⟨c₁, hc₁'⟩).1 := by
      have hv1 : v c₁ = fun i => (((φ ⟨c₁, hc₁'⟩).1 i - c₁ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
        ext i; simp [v, target, hc₁']
      exact (Set.image_mono Set.inter_subset_right).trans
        (hv1 ▸ (ratTranslate_dyadicCube c₁ (φ ⟨c₁, hc₁'⟩).1).subset)
    have himg2 : ratTranslate (v c₂) '' (B ∩ dyadicCube D k c₂) ⊆ dyadicCube D k (φ ⟨c₂, hc₂'⟩).1 := by
      have hv2 : v c₂ = fun i => (((φ ⟨c₂, hc₂'⟩).1 i - c₂ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
        ext i; simp [v, target, hc₂']
      exact (Set.image_mono Set.inter_subset_right).trans
        (hv2 ▸ (ratTranslate_dyadicCube c₂ (φ ⟨c₂, hc₂'⟩).1).subset)
    exact (dyadicCube_pairwiseDisjoint D k hφ_ne).mono himg1 himg2
  · -- C ⊆ A
    exact Set.sdiff_subset
  · -- MeasurableSet C
    refine hA_meas.diff ?_
    exact Finset.measurableSet_biUnion _ fun c _ =>
      measurableSet_ratTranslate_image (v c) (hB_meas.inter (dyadicCube_measurable D k c))
  · -- Bornology.IsBounded C
    exact hA_bdd.subset Set.sdiff_subset
  · -- volume C = volume A - volume B
    set U : Set (Fin D → ℝ) := ⋃ c ∈ outerIdx k, ratTranslate (v c) '' (B ∩ dyadicCube D k c)
    have hU_sub : U ⊆ A := by
      refine Set.iUnion₂_subset fun c hc => ?_
      have hv_eq : v c = fun i => (((φ ⟨c, hc⟩).1 i - c i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
        ext i; simp [v, target, hc]
      have himg : ratTranslate (v c) '' dyadicCube D k c = dyadicCube D k (φ ⟨c, hc⟩).1 :=
        hv_eq ▸ ratTranslate_dyadicCube c (φ ⟨c, hc⟩).1
      exact (Set.image_mono Set.inter_subset_right).trans
        (himg ▸ (hinner_mem k _).mp (φ ⟨c, hc⟩).2)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun c _ =>
        measurableSet_ratTranslate_image (v c) (hB_meas.inter (dyadicCube_measurable D k c))
    have hU_disj : (outerIdx k : Set (Fin D → ℤ)).PairwiseDisjoint
        (fun c => ratTranslate (v c) '' (B ∩ dyadicCube D k c)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      have hc₁' : c₁ ∈ outerIdx k := hc₁
      have hc₂' : c₂ ∈ outerIdx k := hc₂
      have hφ_ne : (φ ⟨c₁, hc₁'⟩).1 ≠ (φ ⟨c₂, hc₂'⟩).1 := by
        intro heq
        exact hne (congrArg Subtype.val (φ.injective (Subtype.ext heq)))
      have himg1 : ratTranslate (v c₁) '' (B ∩ dyadicCube D k c₁) ⊆ dyadicCube D k (φ ⟨c₁, hc₁'⟩).1 := by
        have hv1 : v c₁ = fun i => (((φ ⟨c₁, hc₁'⟩).1 i - c₁ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
          ext i; simp [v, target, hc₁']
        exact (Set.image_mono Set.inter_subset_right).trans
          (hv1 ▸ (ratTranslate_dyadicCube c₁ (φ ⟨c₁, hc₁'⟩).1).subset)
      have himg2 : ratTranslate (v c₂) '' (B ∩ dyadicCube D k c₂) ⊆ dyadicCube D k (φ ⟨c₂, hc₂'⟩).1 := by
        have hv2 : v c₂ = fun i => (((φ ⟨c₂, hc₂'⟩).1 i - c₂ i : ℤ) : ℚ) / (2 : ℚ) ^ k := by
          ext i; simp [v, target, hc₂']
        exact (Set.image_mono Set.inter_subset_right).trans
          (hv2 ▸ (ratTranslate_dyadicCube c₂ (φ ⟨c₂, hc₂'⟩).1).subset)
      exact (dyadicCube_pairwiseDisjoint D k hφ_ne).mono himg1 himg2
    have hB_eq : B = ⋃ c ∈ outerIdx k, (B ∩ dyadicCube D k c) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro hx
        refine ⟨dyadicIndex D k x, ?_, hx, mem_dyadicCube_self D k x⟩
        rw [houter_mem]
        exact ⟨x, mem_dyadicCube_self D k x, hx⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    have hB_disj : (outerIdx k : Set (Fin D → ℤ)).PairwiseDisjoint
        (fun c => B ∩ dyadicCube D k c) := by
      intro c₁ _ c₂ _ hne
      exact (dyadicCube_pairwiseDisjoint D k hne).mono Set.inter_subset_right Set.inter_subset_right
    have hvol_U : volume U = volume B := by
      calc
        volume U = ∑ c ∈ outerIdx k, volume (ratTranslate (v c) '' (B ∩ dyadicCube D k c)) :=
          MeasureTheory.measure_biUnion_finset hU_disj fun c _ =>
            measurableSet_ratTranslate_image (v c) (hB_meas.inter (dyadicCube_measurable D k c))
        _ = ∑ c ∈ outerIdx k, volume (B ∩ dyadicCube D k c) := by
          refine Finset.sum_congr rfl fun c _ => volume_ratTranslate_image (v c) _
        _ = volume (⋃ c ∈ outerIdx k, (B ∩ dyadicCube D k c)) :=
          (MeasureTheory.measure_biUnion_finset hB_disj fun c _ =>
            hB_meas.inter (dyadicCube_measurable D k c)).symm
        _ = volume B := by rw [← hB_eq]
    have hU_ne_top : volume U ≠ ⊤ := by
      rw [hvol_U]
      exact ne_top_of_lt hvol
    rw [MeasureTheory.measure_sdiff hU_sub hU_meas.nullMeasurableSet hU_ne_top, hvol_U]

end NonPeriods

end
