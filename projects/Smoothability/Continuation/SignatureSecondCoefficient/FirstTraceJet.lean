import Continuation.SignatureFirstCoefficient.FirstTrace
import Continuation.SignatureConnectionTraceJet.LaplacianTrace
import Continuation.SignatureRadialSecondJet.All
import Continuation.SignatureLeadingJets.Regularity

/-! # The actual first radial coefficient's inserted Hessian trace -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite
private local instance starHomTopology :
    TopologicalSpace (TotalSpace ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
private local instance starHomFiber :
    FiberBundle ((Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun y : M => (TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ)
omit [T2Space M] in
private theorem multilinear_eval_contMDiff {k : ℕ} {n : ℕ∞ω}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k Euclidean4 (TangentSpace 𝓘(ℝ, Euclidean4)) y}
    {W : Fin k → ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y} {p : M}
    (hA : ContMDiffAt 𝓘(ℝ, Euclidean4) (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Euclidean4) ℝ)) n
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Euclidean4) ℝ)
        (Bundle.continuousMultilinearMap ℝ k Euclidean4 (TangentSpace 𝓘(ℝ, Euclidean4))))) p)
    (hW : ∀ i, ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% (W i)) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) n (fun y => A y (fun i => W i y)) p := by
  induction k with
  | zero =>
    have h := (contMDiffAt_multilinear_bundle_zero.mp hA).2
    convert h using 1
    funext y
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (hA.multilinear_bundle_curry_left.clm_bundle_apply (hW 0))
      (fun i => hW i.succ)
    convert h using 1
    funext y
    change A y (fun i => W i y) = A y (Fin.cons (W 0 y) (fun i => W i.succ y))
    exact congrArg (A y) (Fin.cons_self_tail (fun i => W i y)).symm

omit [T2Space M] in
private theorem twoForm_eval_contMDiff {n : ℕ∞ω}
    {a : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y} {p : M}
    (ha : ContMDiffAt 𝓘(ℝ, Euclidean4) (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun y => (⟨y, a y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% q) p)
    (hr : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent n (T% r) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) n (fun y => a y ![q y, r y]) p := by
  have h := multilinear_eval_contMDiff ha.alternating_bundle_toMultilinear
    (W := ![q, r]) (by intro j; fin_cases j <;> assumption)
  convert h using 1
  funext y
  change a y ![q y, r y] = a y (fun j => ![q, r] j y)
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem trace_smooth
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    {a : Fin 6 → ∀ y : M, TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∀ i, ContMDiffAt 𝓘(ℝ, Euclidean4)
      (𝓘(ℝ, Euclidean4).prod 𝓘(ℝ, Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a i y⟩ : TotalSpace (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace 𝓘(ℝ, Euclidean4) y [⋀^Fin 2]→L[ℝ] ℝ))) p) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2
      (fun y => ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y (a i y)
        ![radialTransportSection g p (b (pairLeft i)) y,
          radialTransportSection g p (b (pairRight i)) y]) p := by
  have hs (w : TangentSpace 𝓘(ℝ, Euclidean4) p) :
      ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4).tangent 2
        (T% (radialTransportSection g p w)) p := by
    obtain ⟨U, hU, _, hh⟩ := radialTransportSection_contMDiffOn g p w
    exact (hh.contMDiffAt hU).of_le (by simp)
  exact ContMDiffAt.sum (fun i _ => twoForm_eval_contMDiff
    ((metricHodgeStarTwoFormEndomorphism g o).contMDiff.contMDiffAt.of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp) |>.clm_bundle_apply (ha i)) (hs _) (hs _))

private theorem scalar_exp_contDiffAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {p : M} {f
  : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 f p) :
    ContDiffAt ℝ 2 (fun z : Euclidean4 => f (expMap g p z)) 0 := by
  have he : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, Euclidean4) 2
      (fun z : Euclidean4 => expMap g p (show TangentSpace 𝓘(ℝ, Euclidean4) p from z)) 0 :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).of_le (by simp)
  have hf' : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 f (expMap g p 0) := by
    simpa only [expMap_zero] using hf
  have hc : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2
      (fun z : Euclidean4 => f (expMap g p z)) (0 : Euclidean4) := hf'.comp (0 : Euclidean4) he
  exact hc.contDiffAt

private theorem weighted_radial_jet (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (p : M) {F : Euclidean4 → ℝ} (hF : ContDiffAt ℝ 2 F 0) (hF0 : F 0 = 0) :
    fderiv ℝ (fderiv ℝ (fun y => (Real.sqrt (normalJacobian g p y))⁻¹ *
      radialIntegral 0 F y)) 0 = (1 / 3 : ℝ) • fderiv ℝ (fderiv ℝ F) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by norm_num))
  have hFon : ContDiffOn ℝ 2 F (Metric.ball 0 r) :=
    fun v hv => (show ContDiffAt ℝ 2 F v from hball hv).contDiffWithinAt
  have h := fderiv_fderiv_mul_radialIntegral_zero 0 Metric.isOpen_ball
    ((convex_ball (0 : Euclidean4) r).starConvex (Metric.mem_ball_self hr)) hFon
    (Metric.mem_ball_self hr) ((contDiffAt_normalJacobian_inv_sqrt_zero g p).of_le (by simp))
    (normalJacobian_inv_sqrt_zero g p) (fderiv_normalJacobian_inv_sqrt_zero g p) hF0
  norm_num at h ⊢
  exact h

private theorem first_trace_smooth
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 (fun y => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o y
      (radialHeatFirstSection g p (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y)
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y]) p := by
  obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatFirstSection_contMDiffOn g p
  exact trace_smooth g o p b (fun i => ((hs _).contMDiffAt (hU.mem_nhds hpU)).of_le (by simp))

private theorem lap_trace_smooth
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 (fun y => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o y
      (rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialTransportAlternatingSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y]) p := by
  obtain ⟨U, hU, hpU, _, hs⟩ := radialTransportAlternatingSection_contMDiffOn g p
  apply trace_smooth g o p b
  intro i
  exact ((contMDiffOn_rawBundleConnLap g ((LeviCivita g).alternating 2)
    inferInstance hU (hs 2 _)).contMDiffAt (hU.mem_nhds hpU)).of_le (by simp)

private theorem scalar_radial_hessian (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (p : M) {A G : M → ℝ}
    (hA : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 A p)
    (hG : ContMDiffAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) 2 G p) (hA0 : A p = 0)
    (hEq : (fun v : Euclidean4 => A (expMap g p v)) =ᶠ[𝓝 0]
      (fun v => (Real.sqrt (normalJacobian g p v))⁻¹ *
        radialIntegral 0 (fun w : Euclidean4 => G (expMap g p w)) v))
    (X : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    abstractHessian g A p X X = (1 / 3 : ℝ) * abstractHessian g G p X X := by
  let F := fun v : Euclidean4 => G (expMap g p v)
  have hF : ContDiffAt ℝ 2 F 0 := scalar_exp_contDiffAt g hG
  have hF0 : F 0 = 0 := by
    have hh := hEq.eq_of_nhds
    change A (expMap g p (0 : Euclidean4)) =
      (Real.sqrt (normalJacobian g p 0))⁻¹ * radialIntegral 0 F 0 at hh
    have he0 : expMap g p (0 : Euclidean4) = p := expMap_zero g p
    rw [he0, normalJacobian_inv_sqrt_zero, one_mul, radialIntegral_zero] at hh
    norm_num at hh
    exact hh.symm.trans hA0
  have hJ := weighted_radial_jet g p hF hF0
  rw [abstractHessian_eq_fderiv_fderiv_expMap g hA,
    abstractHessian_eq_fderiv_fderiv_expMap g hG, hEq.fderiv.fderiv_eq]
  let x : Euclidean4 := X
  change (fderiv ℝ (fderiv ℝ (fun y => (Real.sqrt (normalJacobian g p y))⁻¹ * radialIntegral 0 F
    y)) 0) x x =
    (1 / 3 : ℝ) * (fderiv ℝ (fderiv ℝ F) 0) x x
  rw [hJ]
  simp only [_root_.smul_apply, smul_eq_mul]


/-- The actual first radial heat coefficient has inserted scalar Hessian
`1/6` times the curvature-square contraction. The factor comes from the
unweighted radial integral and the retained moving-frame connection terms. -/
theorem radialHeatFirstSection_hodgeStar_trace_hessian_center
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (X : TangentSpace 𝓘(ℝ, Euclidean4) p) :
    abstractHessian g (fun y => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o y
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y)
        ![radialTransportSection g p (b (pairLeft i)) y,
          radialTransportSection g p (b (pairRight i)) y]) p X X =
      (1 / 6 : ℝ) * ∑ r : Fin 4,
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
            ((riemannOp ((LeviCivita g).alternating 2) p X (b r)).toLinearMap.comp
              (riemannOp ((LeviCivita g).alternating 2) p X (b r)).toLinearMap)) := by
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let A := fun y => ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
    (radialHeatFirstSection g p (a i) y)
    ![radialTransportSection g p (b (pairLeft i)) y,
      radialTransportSection g p (b (pairRight i)) y]
  let G := fun y => ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
      (radialTransportAlternatingSection g p (a i)) y)
    ![radialTransportSection g p (b (pairLeft i)) y,
      radialTransportSection g p (b (pairRight i)) y]
  have hc (w : TangentSpace 𝓘(ℝ, Euclidean4) p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w
  have hA0 : A p = 0 := by
    simpa only [A, hc] using radialHeatFirstSection_hodgeStar_trace_center g o p b hON hpos
  have hh := scalar_radial_hessian g p (first_trace_smooth g o p b)
    (lap_trace_smooth g o p b) hA0
    (radialHeatFirstSection_hodgeStar_trace_radialIntegral g o p b hON hpos) X
  have hjet := metricHodgeStar_radialTwoFormLaplacian_trace_hessian_center g o p b hON hpos X
  change abstractHessian g G p X X = _ at hjet
  change abstractHessian g A p X X = _
  rw [hh, hjet]
  ring

end IndexTheory
