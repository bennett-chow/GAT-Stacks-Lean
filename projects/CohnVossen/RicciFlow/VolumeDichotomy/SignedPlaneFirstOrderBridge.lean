import RicciFlow.VolumeDichotomy.SignedPlaneFirstOrderBounds
import RicciFlow.VolumeDichotomy.HorizontalProjectionJet

/-! # Covariant derivative of the actual Einstein comparison error

The local representation hypothesis is an equality of actual tensor fields.
It is differentiated here; no prescribed first derivative is assumed.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem ricci_matrix_eval (g : SmoothRiemannianMetric I M) (x : M)
    (P Q : TangentSpace I x) : metricRicci g x ![P,Q] = ricciTensor g x P Q := by
  have hv : DifferentialGeometry.Geometry.Curvature.vec2 P Q = ![P,Q] := by
    ext k; fin_cases k <;> rfl
  rw [metricRicci_apply]
  simpa only [hv] using metricRicciAt_apply_eq_ricciTensor g x P Q

omit [I.Boundaryless] in
private theorem four_tensor_moving_frame
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (X W U V Z : SmoothTangentField (I := I) (M := M)) (x : M) :
    iterCov g 4 A 1 x ![X x,W x,U x,V x,Z x] =
      mvfderiv I (fun y => A y ![W y,U y,V y,Z y]) x (X x) -
      A x ![metricCov g (fun y => W y) x (X x),U x,V x,Z x] -
      A x ![W x,metricCov g (fun y => U y) x (X x),V x,Z x] -
      A x ![W x,U x,metricCov g (fun y => V y) x (X x),Z x] -
      A x ![W x,U x,V x,metricCov g (fun y => Z y) x (X x)] := by
  have h := covStep_eval_smooth_slots g 4 A X ![W,U,V,Z] x
  have hs (y : M) : (fun a : Fin 4 => (![W,U,V,Z] a) y) = ![W y,U y,V y,Z y] := by
    ext i; fin_cases i <;> rfl
  simp_rw [hs] at h
  have hc : Fin.cons (X x) ![W x,U x,V x,Z x] = ![X x,W x,U x,V x,Z x] := by
    ext i; fin_cases i <;> rfl
  rw [hc] at h
  have h0 : Function.update ![W x,U x,V x,Z x] (0 : Fin 4)
      (metricCov g (fun y => W y) x (X x)) =
      ![metricCov g (fun y => W y) x (X x),U x,V x,Z x] := by
    ext i; fin_cases i <;> simp
  have h1 : Function.update ![W x,U x,V x,Z x] (1 : Fin 4)
      (metricCov g (fun y => U y) x (X x)) =
      ![W x,metricCov g (fun y => U y) x (X x),V x,Z x] := by
    ext i; fin_cases i <;> simp
  have h2 : Function.update ![W x,U x,V x,Z x] (2 : Fin 4)
      (metricCov g (fun y => V y) x (X x)) =
      ![W x,U x,metricCov g (fun y => V y) x (X x),Z x] := by
    ext i; fin_cases i <;> simp
  have h3 : Function.update ![W x,U x,V x,Z x] (3 : Fin 4)
      (metricCov g (fun y => Z y) x (X x)) =
      ![W x,U x,V x,metricCov g (fun y => Z y) x (X x)] := by
    ext i; fin_cases i <;> simp
  simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three] at h
  change iterCov g 4 A 1 x ![X x,W x,U x,V x,Z x] =
    mvfderiv I (fun y => A y ![W y,U y,V y,Z y]) x (X x) -
      (A x (Function.update ![W x,U x,V x,Z x] 0
          (metricCov g (fun y => W y) x (X x))) +
        A x (Function.update ![W x,U x,V x,Z x] 1
          (metricCov g (fun y => U y) x (X x))) +
        A x (Function.update ![W x,U x,V x,Z x] 2
          (metricCov g (fun y => V y) x (X x))) +
        A x (Function.update ![W x,U x,V x,Z x] 3
          (metricCov g (fun y => Z y) x (X x)))) at h
  rw [h0,h1,h2,h3] at h
  linarith

/-- Differentiating the actual local comparison error gives every normal
motion term, together with the genuine first Ricci and Riemann derivatives. -/
theorem metricNabla_einstein_comparison_error
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν X U V : SmoothTangentField (I := I) (M := M)) (x : M)
    (hrep : ∀ᶠ y in nhds x, ∀ P Q : TangentSpace I y,
      A y ![P,Q] = -ricciTensor g y (ν y) (ν y) * g.inner y P Q +
        metricRm04 g y ![ν y,P,Q,ν y]) :
    let N := metricCov g (fun y => ν y) x (X x)
    metricNabla0S g A x ![X x,U x,V x] =
      -(iterCov g 2 (metricRicci g) 1 x ![X x,ν x,ν x] +
          ricciTensor g x N (ν x) + ricciTensor g x (ν x) N) * g.inner x (U x) (V x) +
        iterCov g 4 (metricRm04 g) 1 x ![X x,ν x,U x,V x,ν x] +
        metricRm04 g x ![N,U x,V x,ν x] + metricRm04 g x ![ν x,U x,V x,N] := by
  let R : M → ℝ := fun y => metricRicci g y ![ν y,ν y]
  let G : M → ℝ := fun y => metricTensorField g y ![U y,V y]
  let T : M → ℝ := fun y => metricRm04 g y ![ν y,U y,V y,ν y]
  have hR : MDifferentiableAt I 𝓘(ℝ,ℝ) R x := by
    have hs (y : M) : (fun k => (![ν,ν] k) y) = ![ν y,ν y] := by
      ext k; fin_cases k <;> rfl
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRicci g) ![ν,ν] x
    simp_rw [hs] at hh
    exact hh.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I 𝓘(ℝ,ℝ) G x := by
    have hs (y : M) : (fun k => (![U,V] k) y) = ![U y,V y] := by
      ext k; fin_cases k <;> rfl
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricTensorField g) ![U,V] x
    simp_rw [hs] at hh
    exact hh.mdifferentiableAt (by simp)
  have hT : MDifferentiableAt I 𝓘(ℝ,ℝ) T x := by
    have hs (y : M) : (fun k => (![ν,U,V,ν] k) y) = ![ν y,U y,V y,ν y] := by
      ext k; fin_cases k <;> rfl
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g) ![ν,U,V,ν] x
    simp_rw [hs] at hh
    exact hh.mdifferentiableAt (by simp)
  have he : (fun y => A y ![U y,V y]) =ᶠ[nhds x] fun y => T y - R y * G y := by
    filter_upwards [hrep] with y hy
    dsimp only [T,R,G]
    rw [ricci_matrix_eval,metricTensorField_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith [hy (U y) (V y)]
  have hd := mvfderiv_eventuallyEq_congr (X x) he
  have hsub := DFunLike.congr_fun (_root_.mvfderiv_sub hT (hR.mul hG)) (X x)
  simp only [sub_apply] at hsub
  change mvfderiv I (fun y => T y-R y*G y) x (X x) =
    mvfderiv I T x (X x)-mvfderiv I (fun y => R y*G y) x (X x) at hsub
  rw [hsub, DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x) hR hG] at hd
  have hRic := metricNabla_twoTensor_moving_frame g (metricRicci g) X ν ν x
  have hMet := metricNabla_twoTensor_moving_frame g (metricTensorField g) X U V x
  have hRm := four_tensor_moving_frame g (metricRm04 g) X ν U V ν x
  have hz : metricNabla0S g (metricTensorField g) x ![X x,U x,V x] = 0 := by
    rw [metricNabla0S_apply]
    change totalNabla0SFun 2 (metricCov g) (metricTensorField g) x
      (Fin.cons (X x) ![U x,V x]) = 0
    rw [totalNabla0SFun_apply_section 2 (metricCov g) X (metricTensorField g) x ![U x,V x]]
    have hh := nabla_metric_zero (metricCov g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) X x
    rw [hh]
    rfl
  rw [hz] at hMet
  rw [metricNabla_twoTensor_moving_frame g A X U V x,hd,
    hrep.self_of_nhds,hrep.self_of_nhds]
  simp only [ricci_matrix_eval] at hRic
  simp only [metricTensorField_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hMet
  change iterCov g 2 (metricRicci g) 1 x ![X x,ν x,ν x] = _ at hRic
  dsimp only [T,R,G] at hd ⊢
  simp only [ricci_matrix_eval,metricTensorField_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] at hd ⊢
  linear_combination -hRm + g.inner x (U x) (V x) * hRic +
    ricciTensor g x (ν x) (ν x) * hMet

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy
open MeasureTheory ProbabilityTheory
open DifferentialGeometry.PDE.RicciFlow.Soliton
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual covariant derivative of every smooth local representative of
the horizontal Einstein comparison error obeys the uniform scalar-band bound.
Both representation hypotheses fix zeroth-order geometric data only. -/
theorem original_horizontal_einstein_error_covariant_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (A : Tensor0SField (I := 𝓘(ℝ,E)) (M := M) ∞ 2)
        (ν : SmoothTangentField (I := 𝓘(ℝ,E)) (M := M)),
      (fun y => ν y) =ᶠ[nhds x] potentialUnitNormal g f →
      (∀ᶠ y in nhds x, ∀ P Q : TangentSpace 𝓘(ℝ,E) y,
        A y ![P,Q] = -ricciTensor g y (ν y) (ν y) * g.inner y P Q +
          metricRm04 g y ![ν y,P,Q,ν y]) →
      ∀ D U V : TangentSpace 𝓘(ℝ,E) x,
      g.inner x D D = 1 → g.inner x U U = 1 → g.inner x V V = 1 →
      |metricNabla0S g A x ![D,U,V]| ≤ C*signedBandError (f x) := by
  obtain ⟨F,C,hF,hC,hbound⟩ := original_horizontal_einstein_error_first_order_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨F,C,hF,hC,?_⟩
  intro x hfx hS A ν hν hrep D U V hD hU hV
  obtain ⟨Xs,hXs⟩ := ContMDiffSection.exists_eq_at
    (I := 𝓘(ℝ,E)) (F := E) (V := TangentSpace 𝓘(ℝ,E)) (n := (⊤ : ℕ∞)) x D
  obtain ⟨Us,hUs⟩ := ContMDiffSection.exists_eq_at
    (I := 𝓘(ℝ,E)) (F := E) (V := TangentSpace 𝓘(ℝ,E)) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Vs,hVs⟩ := ContMDiffSection.exists_eq_at
    (I := 𝓘(ℝ,E)) (F := E) (V := TangentSpace 𝓘(ℝ,E)) (n := (⊤ : ℕ∞)) x V
  have hh := hn.2.2 x
  have hp : 0 < normGradSqFun g f x := by linarith
  have hcov := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt
    ((potentialUnitNormal_contMDiffAt g f.contMDiff x hp).mdifferentiableAt (by simp))
    (by simp) hν
  have he := metricNabla_einstein_comparison_error g A ν Xs Us Vs x hrep
  dsimp only at he
  have hνx : ν x = potentialUnitNormal g f x := hν.self_of_nhds
  rw [hXs,hUs,hVs,hcov,hνx] at he
  rw [he]
  simpa [metricCov,LeviCivita] using hbound x hfx hS D U V hD hU hV

end RicciFlow.VolumeDichotomy
