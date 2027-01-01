/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricTensorEquiv
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

/-!
# Actual smooth pullback of covariant two-tensor sections

The fiber map uses the actual manifold derivative in both ordered slots.
Smoothness is proved in the genuine tensor vector bundle for arbitrary smooth
maps, with no symmetry, positivity, metric, connection, or compactness assumption.
-/
noncomputable section
open Bundle Set Topology Filter ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace SmoothTensorTopology
variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)

/-- Pull an actual tensor fiber back through the derivative of a map. -/
def localPullbackValue (f : M → N) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) (f x)) : Tensor0SSpace 2 𝓘(ℝ, E) x :=
  Tensor0SSpace.ofModel (I := 𝓘(ℝ, E)) (x := x)
    ((Tensor0SSpace.toModel A).compContinuousLinearMap
      (fun _ : Fin 2 => tangentLinearMapToModel (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Each covariant slot is acted on by the actual derivative. -/
theorem localPullbackValue_apply_slots (f : M → N) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) (f x)) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    localPullbackValue f x A v = A (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (v j)) := by
  change Tensor0SSpace.eval (localPullbackValue f x A) v = _
  rw [localPullbackValue, Tensor0SSpace.eval_ofModel,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply, Tensor0SSpace.toModel_apply_tangent,
    Tensor0SSpace.eval_eq]

/-- Local smoothness of the true total-space tensor pullback section. -/
theorem contMDiffAt_localPullbackValue
    (f : M → N) (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (x₀ : M) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x₀) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x (localPullbackValue f x (A (f x)))) x₀ := by
  classical
  rw [contMDiffAt_section]
  let coords : M → Tensor0SModel 2 ℝ E := fun x =>
    ((trivializationAt (Tensor0SModel 2 ℝ E)
      (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) x₀)
      ⟨x, localPullbackValue f x (A (f x))⟩).2
  let eTan := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀
  have hx₀ : x₀ ∈ eTan.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hframe := eTan.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E)
    (∞ : WithTop ℕ∞) (chartModelBasis E)
  obtain ⟨V, hV⟩ := hframe.exists_contMDiffSection_eqOn_nhd eTan.open_baseSet hx₀
  have hpush (j) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := (TangentSpace 𝓘(ℝ, E) : N → Type _))
        (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V j x))) x₀ :=
    (VectorField.contMDiffAt_tangentMap (p := ⟨x₀, V j x₀⟩) hf (le_refl _)).comp
      x₀ (V j).contMDiff.contMDiffAt
  have hcoords : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => eval0SCLE (E := E) 2 (coords x) σ) x₀ := by
    intro σ
    have hbil := A.contMDiff_toBilinear.contMDiffAt.comp x₀ hf
    have htotal := ContMDiffAt.clm_bundle_apply₂
      (E₁ := fun y : N => TangentSpace 𝓘(ℝ, E) y)
      (E₂ := fun y : N => TangentSpace 𝓘(ℝ, E) y)
      (E₃ := fun _ : N => ℝ) (b := f)
      (ψ := fun x => (A (f x)).toBilinear)
      (v := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V (σ 0) x))
      (w := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V (σ 1) x))
      hbil (hpush (σ 0)) (hpush (σ 1))
    have hsmooth := (contMDiffAt_totalSpace.mp htotal).2
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [eTan.open_baseSet.mem_nhds hx₀, hV] with x hx hVx
    rw [eval0SCLE_apply]
    dsimp only [coords]
    rw [Tensor0SSpace.trivializationAt_apply, localPullbackValue_apply_slots]
    change A (f x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
      (eTan.symmL ℝ x (chartModelBasis E (σ j)))) = _
    rw [Tensor0SSpace.toBilinear_apply]
    apply congrArg (fun slots => A (f x) slots)
    funext j
    have hv : eTan.symmL ℝ x (chartModelBasis E (σ j)) = V (σ j) x := by
      rw [hVx (σ j), Bundle.Trivialization.localFrame_apply_of_mem_baseSet (hx := hx)]
      exact eTan.symmL_apply hx _
    fin_cases j <;> rw [hv] <;> rfl
  have hPi := contMDiffAt_pi_space.mpr hcoords
  have hresult := (eval0SCLE (E := E) 2).symm.toContinuousLinearMap.contMDiffAt.comp x₀ hPi
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hresult


/-- Actual section pullback along any supplied smooth map. -/
private def localPullbackField (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) :=
  ⟨fun x => localPullbackValue π₀ x (A (π₀ x)),
    fun x => contMDiffAt_localPullbackValue π₀ A x π₀.contMDiff.contMDiffAt⟩

private theorem localPullbackField_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    localPullbackField π₀ A x v = A (π₀ x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ x (v j)) :=
  localPullbackValue_apply_slots π₀ x (A (π₀ x)) v

/-- Smoothness plus the literal tangent pullback gives an actual linear map. -/
def localPullbackLM (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) →ₗ[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toFun := localPullbackField π₀
  map_add' A B := by
    apply ContMDiffSection.ext
    intro x
    apply tensor0SSpace_ext 2 x
    intro v
    simp only [localPullbackField_apply, ContMDiffSection.coe_add,
      Pi.add_apply, Tensor0SSpace.add_apply]
  map_smul' a A := by
    apply ContMDiffSection.ext
    intro x
    apply tensor0SSpace_ext 2 x
    intro v
    simp only [localPullbackField_apply, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, RingHom.id_apply]


/-- The actual linear section pullback is the fiberwise derivative construction. -/
theorem localPullbackLM_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) (x : M) :
    localPullbackLM π₀ A x = localPullbackValue π₀ x (A (π₀ x)) := rfl

/-- Literal ordered-slot realization of pullback on smooth tensor fields. -/
theorem localPullbackLM_apply_slots (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    localPullbackLM π₀ A x v =
      A (π₀ x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ x (v j)) :=
  localPullbackValue_apply_slots π₀ x (A (π₀ x)) v

/-- Identity maps induce identity tensor pullback. -/
@[simp]
theorem localPullbackLM_id (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    localPullbackLM (ContMDiffMap.id (I := 𝓘(ℝ, E)) (M := M)) A = A := by
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  rw [localPullbackLM_apply_slots]
  change A x (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x (v j)) = A x v
  rw [mfderiv_id]
  rfl

/-- A surjective local diffeomorphism detects equality of all tensor slots. -/
theorem localPullbackLM_injective (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) : Function.Injective (localPullbackLM π₀) := by
  intro A B hAB
  apply ContMDiffSection.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  apply tensor0SSpace_ext 2 (π₀ x)
  intro v
  let D := hπ₀.mfderivToContinuousLinearEquiv (by decide) x
  have he := congrArg (fun C => C x (fun j => D.symm (v j))) hAB
  simp only [localPullbackLM_apply_slots] at he
  have hc (j) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ x (D.symm (v j)) = v j := by
    rw [← hπ₀.mfderivToContinuousLinearEquiv_coe (by decide) x]
    exact D.apply_symm_apply (v j)
  simpa only [hc] using he

variable [T2Space N]

omit [T2Space N] in
/-- The local producer agrees with the pinned geometric diffeomorphism pullback. -/
theorem localPullbackLM_diffeomorph (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPullbackLM Φ.toContMDiffMap A = pullbackTensor02FieldCross Φ A := by
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  rw [localPullbackLM_apply_slots, pullbackTensor02FieldCross_apply]
  rfl

/-- Composition reverses the order of actual tensor pullbacks. -/
theorem localPullbackLM_comp {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P]
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (σ : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E), P⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := P)) :
    localPullbackLM (σ.comp π₀) A = localPullbackLM π₀ (localPullbackLM σ A) := by
  apply ContMDiffSection.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  simp only [localPullbackLM_apply_slots, ContMDiffMap.comp_apply]
  change A (σ (π₀ x)) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (σ ∘ π₀) x (v j)) = _
  rw [mfderiv_comp x (σ.contMDiff.mdifferentiableAt (by simp))
    (π₀.contMDiff.mdifferentiableAt (by simp))]
  rfl

end SmoothTensorTopology
