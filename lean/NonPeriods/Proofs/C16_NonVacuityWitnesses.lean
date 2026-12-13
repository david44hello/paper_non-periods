-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriods.Defs.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# C16: Concrete Non-Vacuity Witnesses

Unconditional explicit witnesses demonstrating that `ModularGroupH`, `SL2Prod`,
`PWWeight` / `DWeight`, `piPowRegion`, `GroupFiberProduct`, and the `r = 0`
instance of `AdjointSeparationData` are concretely inhabited.
-/

@[expose] public section

namespace NonPeriods

private noncomputable def witnessDiagGL2 (K : Type*) [Field K] (u : Kˣ) (d : ℕ) : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![ (u : K) ^ d, 0 ], ![ 0, 1 ]])
    (by
      rw [Matrix.det_fin_two]
      simp [Units.ne_zero])

private noncomputable def witnessUnipGL2 (K : Type*) [Field K] : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![ (1 : K), 1 ], ![ 0, 1 ]])
    (by
      rw [Matrix.det_fin_two]
      simp)

theorem c16_nonvacuity_concrete_witnesses_proved :
    (∃ g : ModularGroupH ℂ (fun _ : Fin 1 => 11),
      g.1 ∉ SL2Prod ℂ 1 ∧ ((sProj ℂ (fun _ : Fin 1 => 11) g : ℂˣ) : ℂ) = 2) ∧
    (∃ s : ModularGroupH ℂ (fun _ : Fin 1 => 11),
      s.1 ∈ SL2Prod ℂ 1 ∧ s ≠ 1) ∧
    (DWeight (fun _ : Fin 1 => 11) ⟨0, fun _ => 1⟩ = 11 ∧
      DWeight (fun _ : Fin 1 => 11) ⟨-10, fun _ => 1⟩ = 1 ∧
      DWeight (fun _ : Fin 1 => 11) ⟨0, fun _ => 2⟩ = 22) ∧
    (∀ n : ℕ, (piPowRegion n).Nonempty) ∧
    (∃ x : GroupFiberProduct (MonoidHom.id ℚˣ) (sProj ℚ (fun _ : Fin 1 => 11)),
      ((x.1.1 : ℚˣ) : ℚ) = 2) ∧
    Nonempty (AdjointSeparationData (⊥ : Subfield ℂ)
      (IntermediateField.adjoin (⊥ : Subfield ℂ) {tPi}) 1 Fin.elim0 Fin.elim0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let u : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let p : AmbientGroup ℂ 1 := (u, fun _ => witnessDiagGL2 ℂ u 11)
    have hp : p ∈ ModularGroupH ℂ (fun _ : Fin 1 => 11) := by
      intro i
      apply Units.ext
      change Matrix.det (witnessDiagGL2 ℂ u 11).1 = ((u ^ 11 : ℂˣ) : ℂ)
      simp [witnessDiagGL2, Matrix.det_fin_two]
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    intro hsl
    have hu1 : u = 1 := hsl.1
    have h21 : (2 : ℂ) = 1 := congrArg Units.val hu1
    norm_num at h21
  · let q : AmbientGroup ℂ 1 := (1, fun _ => witnessUnipGL2 ℂ)
    have hq_sl : q ∈ SL2Prod ℂ 1 := by
      refine ⟨rfl, fun i => ?_⟩
      apply Units.ext
      change Matrix.det (witnessUnipGL2 ℂ).1 = 1
      simp [witnessUnipGL2, Matrix.det_fin_two]
    have hq_H : q ∈ ModularGroupH ℂ (fun _ : Fin 1 => 11) := by
      intro i
      change Matrix.GeneralLinearGroup.det (q.2 i) = q.1 ^ 11
      rw [hq_sl.1, one_pow]
      exact hq_sl.2 i
    refine ⟨⟨q, hq_H⟩, hq_sl, ?_⟩
    intro h1
    have hmat : (witnessUnipGL2 ℂ).1 0 1 = (1 : Mat2 ℂ) 0 1 := by
      have := congrArg (fun x : ModularGroupH ℂ (fun _ : Fin 1 => 11) => (x.1.2 0).1 0 1) h1
      exact this
    simp [witnessUnipGL2] at hmat
  · simp [DWeight]
  · intro n
    refine ⟨(fun _ => (0 : ℝ), (0 : ℝ)), ?_, le_rfl, ?_⟩
    · intro j
      exact ⟨le_rfl, zero_le_one⟩
    · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · let u : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let p : AmbientGroup ℚ 1 := (u, fun _ => witnessDiagGL2 ℚ u 11)
    have hp : p ∈ ModularGroupH ℚ (fun _ : Fin 1 => 11) := by
      intro i
      apply Units.ext
      change Matrix.det (witnessDiagGL2 ℚ u 11).1 = ((u ^ 11 : ℚˣ) : ℚ)
      simp [witnessDiagGL2, Matrix.det_fin_two]
    refine ⟨⟨(u, ⟨p, hp⟩), rfl⟩, rfl⟩
  · refine ⟨{
      hd_min := le_rfl
      hd_ge := fun i => Fin.elim0 i
      tPi_mem_L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton tPi)
      det_eq := fun i => Fin.elim0 i
      lo := 0
      hi := 0
      h_len := by omega
      kernelCoversFactor := fun i => Fin.elim0 i
      not_covers_imp_adj_subset := fun i => Fin.elim0 i
      orbit_trdeg_ge := fun _ => by simp
    }⟩

end NonPeriods

end
