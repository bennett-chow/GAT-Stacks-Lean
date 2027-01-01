/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAxialExtension
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundCarrier

/-! # Metric determination of the axial part of every local cylinder marking -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The squared differential of the axial coordinate is intrinsic to the
source metric and its Ricci tensor. -/
theorem local_cylinder_height_square (t : Iio (0 : ℝ)) (g : SmoothRiemannianMetric I M)
    (f : M → RoundCylinder) (hf : IsLocalDiffeomorph I Cyl ∞ f)
    (hm : localPullMetric (cylinderSliceMetric t) f hf = g) :
    let z : C^∞⟮I, M; ℝ⟯ := ⟨Prod.snd ∘ f,contMDiff_snd.comp hf.contMDiff⟩
    (∀ p, mvfderiv I z p (gradFun g z p) = 1) ∧ ∀ p (v w : TangentSpace I p),
      mvfderiv I z p v * mvfderiv I z p w =
        g.inner p v w - (-2 * (t : ℝ)) * ricciTensor g p v w := by
  intro z
  let G := cylinderSliceMetric t
  let Z : C^∞⟮Cyl, RoundCylinder; ℝ⟯ := ⟨Prod.snd,contMDiff_snd⟩
  constructor
  · intro p
    rw [mvfderiv_real_eq_mfderiv, ← gradFun_metricDual g z]
    change normGradSqFun g z p = 1
    have h := normGradSqFun_localPull G f hf Prod.snd p (Z.contMDiff.mdifferentiableAt (by simp))
    rw [hm] at h
    apply h.trans
    change normGradSqFun (cylinderMetric _) Prod.snd (f p) = 1
    rw [normGradSqFun_def,gradFun_height_eq_cylinderAxis,cylinderMetric_axis_unit]
  intro p v w
  let D := mfderiv I Cyl f p
  have hz (v : TangentSpace I p) : mvfderiv I z p v = (D v).2 := by
    change mvfderiv I (Prod.snd ∘ f) p v = _
    have hsnd : MDifferentiableAt Cyl 𝓘(ℝ) (Prod.snd : RoundCylinder → ℝ) (f p) :=
      Z.contMDiff.mdifferentiableAt (by simp)
    apply (mvfderiv_comp_apply p hsnd (hf.contMDiff.mdifferentiableAt (by simp)) v).trans
    rw [mvfderiv_real_eq_mfderiv,mfderiv_snd]
    rfl
  rw [hz,hz,← hm,ricciTensor_localPull,localPullMetric_inner,cylinderSliceMetric_inner]
  have hr := BryantLaw.ricci_shrinking_cylinder
    (show 0 < -4 * (t : ℝ) by linarith [show (t : ℝ) < 0 from t.2]) (f p) (D v) (D w)
  change ricciTensor (cylinderSliceMetric t) (f p) (D v) (D w) = _ at hr
  rw [hr]
  dsimp only [D,BryantLaw.roundLinkMetric]
  ring

/-- The axial coordinates of any two local model isometries from one metric
differ by an orientation and origin constant on each connected patch. -/
theorem local_cylinder_marking_axis (t : Iio (0 : ℝ)) (g : SmoothRiemannianMetric I M)
    (f k : M → RoundCylinder) (hf : IsLocalDiffeomorph I Cyl ∞ f)
    (hk : IsLocalDiffeomorph I Cyl ∞ k) (hm : localPullMetric (cylinderSliceMetric t) f hf = g)
    (hn : localPullMetric (cylinderSliceMetric t) k hk = g) :
    ∃ ε c : M → ℝ, IsLocallyConstant ε ∧ IsLocallyConstant c ∧
      (∀ p, ε p = 1 ∨ ε p = -1) ∧ ∀ p, (k p).2 = ε p * (f p).2 + c p := by
  let φ : C^∞⟮I, M; ℝ⟯ := ⟨Prod.snd ∘ f,contMDiff_snd.comp hf.contMDiff⟩
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨Prod.snd ∘ k,contMDiff_snd.comp hk.contMDiff⟩
  have hφ := local_cylinder_height_square t g f hf hm
  have hψ := local_cylinder_height_square t g k hk hn
  exact axial_placements_of_equal_square_differentials g φ ψ hφ.1 fun p u v =>
    (hψ.2 p u v).trans (hφ.2 p u v).symm

end BryantBlueprint.SphericalEnd
