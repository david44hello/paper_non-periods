-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NonPeriodsDeep.TauCetiTannakaMT

/-!
# Constructing the complex Hodge action

For every finite sum of pure structures, the Hodge decompositions
give a homomorphism from the complex units into the ambient product of
linear groups. It preserves all rational Hodge tensors. Consequently it
lifts to every closed subgroup containing their common stabilizer.
We use only the action on complex points, as in the generation argument.
-/

@[expose] public section
noncomputable section

namespace NonPeriodsDeep.MumfordTate

open TauCeti TauCeti.Hodge TauCeti.CommHopfAlgCat TensorProduct
open scoped TensorProduct MatrixGroups

section Grading

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W}
    {k : ℤ} (hs : HodgeStructureOn W ω k)

/-- Multiply the degree-p component by z to the power p, then sum. -/
def grading (z : ℂˣ) : Module.End ℂ W :=
  DirectSum.toModule ℂ ℤ W (fun p => (z.val ^ p) • (hs.piece p).subtype) ∘ₗ
    hs.decomposition.toLinearMap

theorem grading_apply (z : ℂˣ) (p : ℤ) (x : W) (hx : x ∈ hs.piece p) :
    grading hs z x = (z.val ^ p) • x := by
  rw [grading, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hs.decomposition_apply_of_mem hx, DirectSum.toModule_lof]
  rfl

def gradingHom : ℂˣ →* Module.End ℂ W where
  toFun := grading hs
  map_one' := by
    apply hs.addHom_ext_of_piece
    intro p x hx
    rw [grading_apply hs _ _ _ hx, Units.val_one, one_zpow, one_smul]
    rfl
  map_mul' a b := by
    apply hs.addHom_ext_of_piece
    intro p x hx
    rw [grading_apply hs _ _ _ hx, Module.End.mul_apply, grading_apply hs b _ _ hx,
      map_smul, grading_apply hs a _ _ hx, smul_smul, Units.val_mul, mul_zpow, mul_comm]

end Grading

namespace Family

variable (P : Family)

/-- Write the grading action in the rational bases, after complexification. -/
def gradingMatrix (i : P.Index) :
    ℂˣ →* Matrix.GeneralLinearGroup (Fin (P.part i).dim) ℂ :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.congrLinearEquiv
        (TensorProduct.piScalarRight ℚ ℂ ℂ (Fin (P.part i).dim))).toMonoidHom.comp
      (gradingHom (P.part i).hs).toHomUnits)

def hodgeAction : ℂˣ →* WithConv (P.ambient →ₐ[ℚ] ℂ) :=
  (matrices (CommAlgCat.of ℚ ℂ) P).symm.toMonoidHom.comp
    (MonoidHom.pi (gradingMatrix P))

theorem matrix_hodgeAction (z : ℂˣ) (i : P.Index) :
    matrices (CommAlgCat.of ℚ ℂ) P (hodgeAction P z) i = gradingMatrix P i z := by
  rw [hodgeAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

/-- The constructed point acts as prescribed on every generating summand. -/
theorem hasHodgeAction (i : P.Index) : HasHodgeAction (hodgeAction P) (P.generators i) := by
  intro z p x hx
  let e := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin (P.part i).dim)
  apply e.injective
  have h := LinearMap.congr_fun (matrices_action (CommAlgCat.of ℚ ℂ) P (hodgeAction P z) i) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, matrix_hodgeAction] at h
  refine h.trans ?_
  rw [gradingMatrix, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  change e (grading (P.part i).hs z (e.symm (e x))) = e _
  rw [LinearEquiv.symm_apply_apply, grading_apply _ _ _ _ hx]

/-- Lift along the closed immersion using the geometric containment on
complex points. The pointwise lift is automatically multiplicative. -/
def liftHodgeAction (J : HopfIdeal ℚ P.ambient)
    (hinc : quotientPointsSubgroup P.ambient (ideal P.generators) (CommAlgCat.of ℚ ℂ) ≤
      quotientPointsSubgroup P.ambient J (CommAlgCat.of ℚ ℂ)) :
    ℂˣ →* WithConv (quotient P.ambient J →ₐ[ℚ] ℂ) :=
  let q := MonoidHom.ofInjective
    (f := (quotientPointsHom P.ambient J (CommAlgCat.of ℚ ℂ)).hom)
    (quotientPointsHom_injective P.ambient J (CommAlgCat.of ℚ ℂ))
  q.symm.toMonoidHom.comp ((hodgeAction P).codRestrict _
    (fun z => hinc (cocharacter_mem P.generators (hodgeAction P) (hasHodgeAction P) z)))

theorem liftHodgeAction_spec (J : HopfIdeal ℚ P.ambient)
    (hinc : quotientPointsSubgroup P.ambient (ideal P.generators) (CommAlgCat.of ℚ ℂ) ≤
      quotientPointsSubgroup P.ambient J (CommAlgCat.of ℚ ℂ)) :
    (AlgHom.mapDomain (mkQuotient P.ambient J).hom).comp (liftHodgeAction P J hinc) =
      hodgeAction P := by
  apply MonoidHom.ext
  intro z
  let q := MonoidHom.ofInjective
    (f := (quotientPointsHom P.ambient J (CommAlgCat.of ℚ ℂ)).hom)
    (quotientPointsHom_injective P.ambient J (CommAlgCat.of ℚ ℂ))
  let x : quotientPointsSubgroup P.ambient J (CommAlgCat.of ℚ ℂ) :=
    ⟨hodgeAction P z, hinc (cocharacter_mem _ _ (hasHodgeAction P) z)⟩
  exact congrArg Subtype.val (q.apply_symm_apply x)

/-- The full ambient equality for a finite family. There is no hypothesis
supplying a Hodge cocharacter, its action or its membership in either
group. The orbit, geometric containment, block and Tate data remain inputs. -/
theorem thm_6_2 (J : HopfIdeal ℚ P.ambient)
    (hinc : quotientPointsSubgroup P.ambient (ideal P.generators) (CommAlgCat.of ℚ ℂ) ≤
      quotientPointsSubgroup P.ambient J (CommAlgCat.of ℚ ℂ))
    (ho : OrbitAlong P.generators (mkQuotient P.ambient J))
    {r : ℕ} (block : Fin r → SL(2, ℂ) →* WithConv (quotient P.ambient J →ₐ[ℚ] ℂ))
    (hn : ∀ i, (block i).range.Normal)
    (hc : ∀ i, CrossesDegrees P.generators
      ((AlgHom.mapDomain (mkQuotient P.ambient J).hom).comp (block i)))
    (s : WithConv (P.ambient →ₐ[ℚ] ℂ) →* ℂˣ)
    (hk : (s.comp (AlgHom.mapDomain (mkQuotient P.ambient J).hom)).ker ≤
      ⨆ i, (block i).range)
    (ht : TateCharacter P.generators s) :
    ideal P.generators = J ∧
      P.mumfordTate = (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of ℚ)).functor.obj
        (Opposite.op (quotient P.ambient J)) := by
  have h := thm_6_2_ambient P.generators J hinc ho block hn hc s hk ht
    (liftHodgeAction P J hinc) (by
      rw [liftHodgeAction_spec]
      exact hasHodgeAction P)
  exact ⟨h, scheme_eq P J h⟩

end Family

end NonPeriodsDeep.MumfordTate

end

end
