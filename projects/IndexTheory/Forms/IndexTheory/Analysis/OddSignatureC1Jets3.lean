import IndexTheory.Geometry.RadialHeatFirstSection
import IndexTheory.Geometry.RadialHeatSourceSmoothness
import IndexTheory.Connection.RadialTwoFormEvaluationHessian
import IndexTheory.Geometry.NormalCoordinateHessian
import IndexTheory.Analysis.RadialIntegralNaturality
import IndexTheory.Algebra.HeatTraceC1Algebra
import IndexTheory.Geometry.EtaEvenRoundSphere3

/-!
# Jets at the centre for the `c₁` coefficient of the odd signature heat trace (dimension three)

* First jet of the first radial heat coefficient at its centre: `∇_X (U₁ a)(p) = ½ ∇_X F_a(p)`.
* `⋆`-coordinates of two-covectors in a frame and the `⋆`-basis `⋆eᶜ = e^{c+1} ∧ e^{c+2}`.
* Symmetry of the curvature-potential jet: in an orthonormal frame, `a ↦ ∇_X (W (U₀ a))(p)` is a
  symmetric matrix in `⋆`-coordinates (Ricci symmetry and pair symmetry of `Rm` along the radial
  frame).
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The transport source of the first radial heat coefficient, `F_a = tr ∇² U₀ a - W(U₀ a)`. -/
def radialHeatFirstSource (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => rawBundleConnLap g ((LeviCivita g).alternating 2) (radialHeatLeadingSection g p a) y -
    metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)

omit [T2Space M] [I.Boundaryless] in
private theorem eta_multilinear_eval_contMDiff {k : ℕ} {n : ℕ∞ω}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    {W : Fin k → ∀ y : M, TangentSpace I y} {p : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)) n
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) p)
    (hW : ∀ i, ContMDiffAt I I.tangent n (T% (W i)) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => A y (fun i => W i y)) p := by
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

omit [T2Space M] [I.Boundaryless] in
private theorem eta_twoForm_eval_contMDiff {n : ℕ∞ω}
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt I I.tangent n (T% q) p)
    (hr : ContMDiffAt I I.tangent n (T% r) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => a y ![q y, r y]) p := by
  have h := eta_multilinear_eval_contMDiff ha.alternating_bundle_toMultilinear
    (W := ![q, r]) (by intro j; fin_cases j; exact hq; exact hr)
  convert h using 1
  funext y
  change a y ![q y, r y] = a y (fun j => ![q, r] j y)
  congr 1
  funext j
  fin_cases j <;> rfl

omit [I.Boundaryless] in
private theorem eta_twoForm_eval_mvfderiv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : MDifferentiableAt I I.tangent (T% q) p)
    (hr : MDifferentiableAt I I.tangent (T% r) p) (X : TangentSpace I p) :
    mvfderiv I (fun y => a y ![q y, r y]) p X =
      cov.alternating 2 a p X ![q p, r p] +
      a p ![cov q p X, r p] + a p ![q p, cov r p X] := by
  have h := cov.alternating_apply_of_mdifferentiableAt 2 ![q, r] ha
    (by intro j; fin_cases j; exact hq; exact hr) X
  have hv : (fun j => ![q, r] j p) = ![q p, r p] := by
    funext j
    fin_cases j <;> rfl
  have hf : (fun y => a y (fun j => ![q, r] j y)) = (fun y => a y ![q y, r y]) := by
    funext y
    congr 1
    funext j
    fin_cases j <;> rfl
  have h0 : Function.update ![q p, r p] (0 : Fin 2) (cov q p X) = ![cov q p X, r p] := by
    funext j
    fin_cases j <;> simp
  have h1 : Function.update ![q p, r p] (1 : Fin 2) (cov r p X) = ![q p, cov r p X] := by
    funext j
    fin_cases j <;> simp
  rw [hv, hf, Fin.sum_univ_two] at h
  change cov.alternating 2 a p X ![q p, r p] =
    mvfderiv I (fun y => a y ![q y, r y]) p X -
      (a p (Function.update ![q p, r p] 0 (cov q p X)) +
        a p (Function.update ![q p, r p] 1 (cov r p X))) at h
  rw [h0, h1] at h
  linarith

/-- At the centre of the exponential chart, the differential of a scalar function is the
ordinary derivative of its exponential pullback. -/
theorem exists_hasFDerivAt_expMap_eq_mvfderiv (g : SmoothRiemannianMetric I M) {p : M}
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun z : E => f (expMap g p z)) L 0 ∧
      ∀ X : TangentSpace I p, L X = mvfderiv I f p X := by
  have he : MDifferentiableAt 𝓘(ℝ, E) I (fun z : E => expMap g p z) (0 : E) :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p (w := 0)
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).mdifferentiableAt (by simp)
  have h0 : expMap g p (0 : E) = p := expMap_zero g p
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℝ) f (expMap g p (0 : E)) := by
    rw [h0]
    exact hf
  have hc : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ fun z : E => expMap g p z) 0
      ((mfderiv I 𝓘(ℝ, ℝ) f (expMap g p (0 : E))).comp
        (mfderiv 𝓘(ℝ, E) I (fun z : E => expMap g p z) 0)) :=
    hf'.hasMFDerivAt.comp 0 he.hasMFDerivAt
  have hid : mfderiv 𝓘(ℝ, E) I (fun z : E => expMap g p z) 0 = ContinuousLinearMap.id ℝ E :=
    mfderiv_expMap_at_zero g p
  refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.mp hc, fun X => ?_⟩
  change mfderiv I 𝓘(ℝ, ℝ) f (expMap g p (0 : E))
    (mfderiv 𝓘(ℝ, E) I (fun z : E => expMap g p z) 0 X) = _
  rw [hid]
  change mfderiv I 𝓘(ℝ, ℝ) f (expMap g p (0 : E)) X = mvfderiv I f p X
  clear hc hf'
  revert X
  generalize expMap g p (0 : E) = q at h0
  subst h0
  intro X
  rfl

private def eta_evalCLM (p : M) (u w : TangentSpace I p) :
    (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun α => α ![u, w]
     map_add' := by intro α β; rfl
     map_smul' := by intro r α; rfl } :
     (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem eta_radial_eval (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u w : TangentSpace I p) :
    radialTransportAlternatingSection g p α y
      ![radialTransportSection g p u y, radialTransportSection g p w y] = α ![u, w] := by
  have he := radialTransportAlternatingSection_apply_radial g p y α hy ![u, w]
  convert he using 2
  funext j
  fin_cases j <;> rfl

/-- The weighted source of the first coefficient, evaluated on the radial frame, is the
Jacobian weight times the source evaluated on the radial frame. -/
private theorem eta_source_eval (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u w : TangentSpace I p) (z : E) :
    (Real.sqrt (normalJacobian g p z) •
      (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from z)) -
          metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from z))
            (radialHeatLeadingSection g p a (expMap g p (show TangentSpace I p from z)))).compContinuousLinearMap
          (radialTransportLinearMapAt g p (expMap g p (show TangentSpace I p from z))).toContinuousLinearMap))
      ![u, w] =
      Real.sqrt (normalJacobian g p z) *
        radialHeatFirstSource g p a (expMap g p z)
          ![radialTransportSection g p u (expMap g p z),
            radialTransportSection g p w (expMap g p z)] := by
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  change radialHeatFirstSource g p a (expMap g p z)
      ((radialTransportLinearMapAt g p (expMap g p z)) ∘ ![u, w]) = _
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **First jet of the first radial heat coefficient at its centre:**
`∇_X (U₁ a)(p) = ½ ∇_X F_a(p)`. -/
theorem radialHeatFirstSection_nabla_center (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p X =
      (1 / 2 : ℝ) • (LeviCivita g).alternating 2 (radialHeatFirstSource g p a) p X := by
  -- smoothness of the two sections and of the radial frame
  obtain ⟨U₁, hU₁, hpU₁, _, hs₁⟩ := radialHeatFirstSection_contMDiffOn g p
  obtain ⟨UF, hUF, hpUF, _, hsF⟩ := radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  have h₁ := (hs₁ a).contMDiffAt (hU₁.mem_nhds hpU₁)
  have hF : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialHeatFirstSource g p a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p :=
    (hsF a).contMDiffAt (hUF.mem_nhds hpUF)
  have hE (w : TangentSpace I p) :
      ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p w)) p := by
    obtain ⟨U, hU, _, hh⟩ := radialTransportSection_contMDiffOn g p w
    exact hh.contMDiffAt hU
  have hz (w : TangentSpace I p) : LeviCivita g (radialTransportSection g p w) p X = 0 :=
    radialTransportSection_nabla_center_zero g p w X ((hE w).mdifferentiableAt (by simp))
  have hc (w : TangentSpace I p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w (0 : TangentSpace I p)
      (by simpa only [norm_zero] using radialRadius_pos g p)
  -- the scalar evaluations
  ext v
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  set u := v 0
  set w := v 1
  let φ₁ : M → ℝ := fun y => radialHeatFirstSection g p a y
    ![radialTransportSection g p u y, radialTransportSection g p w y]
  let φF : M → ℝ := fun y => radialHeatFirstSource g p a y
    ![radialTransportSection g p u y, radialTransportSection g p w y]
  have hφ₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ₁ p :=
    (eta_twoForm_eval_contMDiff h₁ (hE u) (hE w)).mdifferentiableAt (by simp)
  have hφF : MDifferentiableAt I 𝓘(ℝ, ℝ) φF p :=
    (eta_twoForm_eval_contMDiff hF (hE u) (hE w)).mdifferentiableAt (by simp)
  have he₁ := eta_twoForm_eval_mvfderiv (LeviCivita g) (h₁.mdifferentiableAt (by simp))
    ((hE u).mdifferentiableAt (by simp)) ((hE w).mdifferentiableAt (by simp)) X
  have heF := eta_twoForm_eval_mvfderiv (LeviCivita g) (hF.mdifferentiableAt (by simp))
    ((hE u).mdifferentiableAt (by simp)) ((hE w).mdifferentiableAt (by simp)) X
  rw [hz, hz, hc, hc, (radialHeatFirstSection g p a p).map_coord_zero 0 rfl,
    (radialHeatFirstSection g p a p).map_coord_zero 1 rfl, add_zero, add_zero] at he₁
  rw [hz, hz, hc, hc, (radialHeatFirstSource g p a p).map_coord_zero 0 rfl,
    (radialHeatFirstSource g p a p).map_coord_zero 1 rfl, add_zero, add_zero] at heF
  rw [hv, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change (LeviCivita g).alternating 2 (radialHeatFirstSection g p a) p X ![u, w] =
    1 / 2 * (LeviCivita g).alternating 2 (radialHeatFirstSource g p a) p X ![u, w]
  rw [← he₁, ← heF]
  -- exponential-coordinate derivatives
  obtain ⟨L₁, hL₁, hL₁eq⟩ := exists_hasFDerivAt_expMap_eq_mvfderiv g hφ₁
  obtain ⟨LF, hLF, hLFeq⟩ := exists_hasFDerivAt_expMap_eq_mvfderiv g hφF
  rw [← hL₁eq, ← hLFeq]
  obtain ⟨r, hr, hle, hG⟩ := radialHeatLeadingSection_weighted_source_contDiffOn g p
  let ev := eta_evalCLM p u w
  let Ψ : E → ℝ := fun z => ev (Real.sqrt (normalJacobian g p z) •
    (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
      (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from z)) -
        metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from z))
          (radialHeatLeadingSection g p a (expMap g p (show TangentSpace I p from z)))).compContinuousLinearMap
        (radialTransportLinearMapAt g p (expMap g p (show TangentSpace I p from z))).toContinuousLinearMap))
  have hΨ : ContDiffOn ℝ ∞ Ψ (Metric.ball 0 r) := ev.contDiff.comp_contDiffOn (hG a)
  have hstar := (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) 0 :=
    ((hΨ.differentiableOn (by simp)) 0 (Metric.mem_ball_self hr)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) |>.hasFDerivAt
  have hRI : HasFDerivAt (radialIntegral 0 Ψ) ((1 / 2 : ℝ) • fderiv ℝ Ψ 0) 0 := by
    have h := hasFDerivAt_radialIntegral 0 Metric.isOpen_ball hstar (hΨ.of_le (by simp))
      (Metric.mem_ball_self hr)
    rw [radialIntegral_zero] at h
    convert h using 2
    norm_num
  let j : E → ℝ := fun z => (Real.sqrt (normalJacobian g p z))⁻¹
  have hj : HasFDerivAt j (0 : E →L[ℝ] ℝ) 0 := by
    have h := ((contDiffAt_normalJacobian_inv_sqrt_zero g p).differentiableAt (by simp)).hasFDerivAt
    rwa [fderiv_normalJacobian_inv_sqrt_zero] at h
  have hj0 : j 0 = 1 := normalJacobian_inv_sqrt_zero g p
  have hA : HasFDerivAt (fun z => j z * radialIntegral 0 Ψ z) ((1 / 2 : ℝ) • fderiv ℝ Ψ 0) 0 := by
    have h := hj.mul hRI
    rw [hj0] at h
    convert h using 1
    simp
  have hB : HasFDerivAt (fun z => j z * Ψ z) (fderiv ℝ Ψ 0) 0 := by
    have h := hj.mul hΨ0
    rw [hj0] at h
    convert h using 1
    simp
  -- the eventual identities in exponential coordinates
  have he0 := expMap_contMDiffAt_infty_of_norm_lt_radius g p (w := 0)
    (by simpa only [norm_zero] using expMapC2Radius_pos g p)
  have heD : ∀ᶠ z : E in 𝓝 0, expMap g p z ∈ radialTransportSectionDomain g p :=
    he0.continuousAt.preimage_mem_nhds ((radialTransportSectionDomain_isOpen g p).mem_nhds (by
      change expMap g p (0 : TangentSpace I p) ∈ radialTransportSectionDomain g p
      rw [expMap_zero]
      exact mem_radialTransportSectionDomain_self g p))
  have hevent : ∀ᶠ z : E in 𝓝 0, z ∈ Metric.ball (0 : E) r ∧
      expMap g p z ∈ radialTransportSectionDomain g p :=
    (show ∀ᶠ z : E in 𝓝 0, z ∈ Metric.ball (0 : E) r from Metric.ball_mem_nhds 0 hr).and heD
  have h₁eq : (fun z : E => φ₁ (expMap g p z)) =ᶠ[𝓝 0]
      fun z => j z * radialIntegral 0 Ψ z := by
    filter_upwards [hevent] with z hz
    have hzr : ‖z‖ < expMapC2Radius g p :=
      lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1) hle
    have hcoord : normalChartAt g p (expMap g p z) = z := by
      have h := normalChartAt_expMap_smul g p z 1
        (ball_subset_normalChartAt_target g p (by simpa only [one_smul] using hzr))
      simpa only [one_smul] using h
    change radialHeatFirstSection g p a (expMap g p z) _ = _
    have hfirst : radialHeatFirstSection g p a (expMap g p z) =
        j z • radialTransportAlternatingSection g p
          (radialIntegral 0 (fun v : E => Real.sqrt (normalJacobian g p v) •
            (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
              (rawBundleConnLap g ((LeviCivita g).alternating 2)
                  (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from v)) -
                metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from v))
                  (radialHeatLeadingSection g p a
                    (expMap g p (show TangentSpace I p from v)))).compContinuousLinearMap
                (radialTransportLinearMapAt g p
                  (expMap g p (show TangentSpace I p from v))).toContinuousLinearMap)) z)
          (expMap g p z) := by
      change (Real.sqrt (normalJacobian g p (normalChartAt g p (expMap g p z))))⁻¹ •
        radialTransportAlternatingSection g p (radialIntegral 0 _ (normalChartAt g p (expMap g p z)))
          (expMap g p z) = _
      rw [hcoord]
    rw [hfirst, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      eta_radial_eval g p (expMap g p z) hz.2]
    congr 1
    exact map_radialIntegral ev 0 hstar (hG a).continuousOn hz.1
  have hFeq : (fun z : E => φF (expMap g p z)) =ᶠ[𝓝 0] fun z => j z * Ψ z := by
    filter_upwards [hevent] with z hz
    have hzr : ‖z‖ < expMapC2Radius g p :=
      lt_of_lt_of_le (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1) hle
    have hJ : 0 < normalJacobian g p z :=
      normalJacobian_pos g p (mem_expMapDiffeo_source_of_norm_lt_radius g p hzr)
    have hs : Real.sqrt (normalJacobian g p z) ≠ 0 := (Real.sqrt_pos.mpr hJ).ne'
    have hΨz : Ψ z = Real.sqrt (normalJacobian g p z) * φF (expMap g p z) :=
      eta_source_eval g p a u w z
    change φF (expMap g p z) = j z * Ψ z
    rw [hΨz]
    change φF (expMap g p z) = (Real.sqrt (normalJacobian g p z))⁻¹ *
      (Real.sqrt (normalJacobian g p z) * φF (expMap g p z))
    field_simp
  have hL₁' := hL₁.unique (hA.congr_of_eventuallyEq h₁eq)
  have hLF' := hLF.unique (hB.congr_of_eventuallyEq hFeq)
  rw [hL₁', hLF']
  rfl

end IndexTheory

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory
open IndexTheory.HeatTraceC1

section StarCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The `⋆`-coordinates `½ Σ_{ij} ε_{ijc} α(bᵢ, bⱼ)` of a two-covector at `p`. -/
def starCoord {p : M} (b : Fin 3 → TangentSpace I p)
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, eps3 i j c * α ![b i, b j]

theorem starCoord_add {p : M} (b : Fin 3 → TangentSpace I p)
    (α β : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3) :
    starCoord b (α + β) c = starCoord b α c + starCoord b β c := by
  simp only [starCoord, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]

theorem starCoord_smul {p : M} (b : Fin 3 → TangentSpace I p) (r : ℝ)
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : Fin 3) :
    starCoord b (r • α) c = r * starCoord b α c := by
  simp only [starCoord, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem eta_twoForm_swap {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) : α ![u, v] = -α ![v, u] := by
  have h := α.map_swap (v := ![v, u]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have hv : (![v, u] ∘ Equiv.swap 0 1) = ![u, v] := by
    funext a; fin_cases a <;> rfl
  rw [hv] at h
  exact h

private theorem eta_twoForm_diag {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u : V) : α ![u, u] = 0 :=
  α.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

/-- Reconstruction of a two-covector from its `⋆`-coordinates. -/
theorem apply_eq_sum_eps3_starCoord {p : M} (b : Fin 3 → TangentSpace I p)
    (α : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin 3) :
    α ![b i, b j] = ∑ e, eps3 i j e * starCoord b α e := by
  have h01 := eta_twoForm_swap α (b 0) (b 1)
  have h02 := eta_twoForm_swap α (b 0) (b 2)
  have h12 := eta_twoForm_swap α (b 1) (b 2)
  have d0 := eta_twoForm_diag α (b 0)
  have d1 := eta_twoForm_diag α (b 1)
  have d2 := eta_twoForm_diag α (b 2)
  fin_cases i <;> fin_cases j <;>
    simp only [starCoord, Fin.sum_univ_three, eps3] <;> norm_num <;> linarith

end StarCoordinates

section StarBasis
open DifferentialGeometry.Geometry.Curvature Matrix ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The `⋆`-basis two-covector `⋆eᶜ = e^{c+1} ∧ e^{c+2}` of a frame. -/
def starBasis {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) (c : Fin 3) :
    TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ :=
  elementaryCovector b.cDualBasis ![c + 1, c + 2]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem starBasis_apply {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (c i j : Fin 3) : starBasis b c ![b i, b j] = eps3 i j c := by
  rw [starBasis, elementaryCovector_apply, Matrix.det_fin_two]
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [eps3] <;> norm_num

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem starCoord_starBasis {p : M} (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (e c : Fin 3) : starCoord (⇑b) (starBasis b c) e = if e = c then 1 else 0 := by
  simp only [starCoord, starBasis_apply]
  fin_cases e <;> fin_cases c <;> simp [Fin.sum_univ_three, eps3] <;> norm_num

end StarBasis

section PotentialSymmetry
open DifferentialGeometry.Geometry.Curvature ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem eta_T_symm_core (J : ℝ) (R : Fin 3 → Fin 3 → ℝ)
    (Q : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (e c : Fin 3) :
    ∑ i, ∑ j, eps3 i j e * (J * ((∑ p, (R p i + R i p) * eps3 p j c) +
      (∑ p, (R p j + R j p) * eps3 i p c) +
      ∑ p, ∑ q, (Q p q i j + Q i j p q) * eps3 p q c)) =
    ∑ i, ∑ j, eps3 i j c * (J * ((∑ p, (R p i + R i p) * eps3 p j e) +
      (∑ p, (R p j + R j p) * eps3 i p e) +
      ∑ p, ∑ q, (Q p q i j + Q i j p q) * eps3 p q e)) := by
  fin_cases e <;> fin_cases c <;> simp only [Fin.sum_univ_three, eps3] <;> norm_num <;> ring

private theorem eta_T_symm (J : ℝ) (R : Fin 3 → Fin 3 → ℝ)
    (Q : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (hR : ∀ p i, R p i = R i p)
    (hQ : ∀ p q i j, Q p q i j = Q i j p q) (e c : Fin 3) :
    ∑ i, ∑ j, eps3 i j e * (J * ((∑ p, R p i * eps3 p j c) + (∑ p, R p j * eps3 i p c) +
      ∑ p, ∑ q, Q p q i j * eps3 p q c)) =
    ∑ i, ∑ j, eps3 i j c * (J * ((∑ p, R p i * eps3 p j e) + (∑ p, R p j * eps3 i p e) +
      ∑ p, ∑ q, Q p q i j * eps3 p q e)) := by
  have hR' : R = fun p i => (fun p i => R p i / 2) p i + (fun p i => R p i / 2) i p := by
    funext p i
    show R p i = R p i / 2 + R i p / 2
    rw [← hR p i]
    ring
  have hQ' : Q = fun p q i j => (fun p q i j => Q p q i j / 2) p q i j +
      (fun p q i j => Q p q i j / 2) i j p q := by
    funext p q i j
    show Q p q i j = Q p q i j / 2 + Q i j p q / 2
    rw [← hQ p q i j]
    ring
  rw [hR', hQ']
  exact eta_T_symm_core J _ _ e c

/-- The radial frame at a point of the radial domain, as a basis. -/
private def eta_radialFrame (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p)) :
    Module.Basis (Fin 3) ℝ (TangentSpace I y) :=
  b.map (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
    ⟨radialTransportSection_injective g p y hy, radialTransportLinearMapAt_surjective g p y hy⟩)

private theorem eta_radialFrame_apply (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (i : Fin 3) : eta_radialFrame g p y hy b i = radialTransportSection g p (b i) y := rfl

/-- Pointwise symmetry of the frame contraction of `W(U₀ ⋆eᶜ)` along the radial frame. -/
private theorem eta_potential_frame_symm (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (y : M) (hy : y ∈ radialTransportSectionDomain g p) (e c : Fin 3) :
    ∑ i, ∑ j, eps3 i j e * metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b c) y)
        ![radialTransportSection g p (b i) y, radialTransportSection g p (b j) y] =
      ∑ i, ∑ j, eps3 i j c * metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b e) y)
        ![radialTransportSection g p (b i) y, radialTransportSection g p (b j) y] := by
  let bY := eta_radialFrame g p y hy b
  have hONY : ∀ i j, g.inner y (bY i) (bY j) = if i = j then 1 else 0 := by
    intro i j
    rw [eta_radialFrame_apply, eta_radialFrame_apply]
    exact (radialTransportSection_inner_eq g p (b i) (b j) y hy).trans (hON i j)
  let J : ℝ := (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹
  have hU : ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, radialHeatLeadingSection g p a y =
      J • radialTransportAlternatingSection g p a y := fun a => rfl
  have hval : ∀ (d : Fin 3) (p' q : Fin 3),
      radialTransportAlternatingSection g p (starBasis b d) y ![bY p', bY q] = eps3 p' q d := by
    intro d p' q
    rw [eta_radialFrame_apply, eta_radialFrame_apply, eta_radial_eval g p y hy, starBasis_apply]
  have hW : ∀ (d i j : Fin 3), metricTwoFormCurvaturePotential g y
      (radialHeatLeadingSection g p (starBasis b d) y)
      ![radialTransportSection g p (b i) y, radialTransportSection g p (b j) y] =
      J * ((∑ p', metricRicciAt g y ![bY p', bY i] * eps3 p' j d) +
        (∑ p', metricRicciAt g y ![bY p', bY j] * eps3 i p' d) +
        ∑ p', ∑ q, metricRm04At g y ![bY p', bY q, bY i, bY j] * eps3 p' q d) := by
    intro d i j
    rw [hU, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    have h := metricTwoFormCurvaturePotential_apply_orthonormal g y bY hONY
      (radialTransportAlternatingSection g p (starBasis b d) y) i j
    change metricTwoFormCurvaturePotential g y
      (radialTransportAlternatingSection g p (starBasis b d) y) ![bY i, bY j] = _
    rw [h]
    simp only [hval]
  simp only [hW]
  have hvec2 (u v : TangentSpace I y) : vec2 u v = ![u, v] := by
    funext z; fin_cases z <;> rfl
  have hvec4 (u v w z : TangentSpace I y) : vec4 u v w z = ![u, v, w, z] := by
    funext r; fin_cases r <;> rfl
  apply eta_T_symm
  · intro p' i
    have h := metricRicciAt_symm g y (bY p') (bY i)
    simpa only [hvec2] using h
  · intro p' q i j
    have h := Geometry.Connection.rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes (bY p') (bY q) (bY i) (bY j)
    simpa only [metricRm04_apply, hvec4] using h

omit [FiniteDimensional ℝ E] in
private theorem eta_clm_sum_apply (L : Fin 3 → Fin 3 → (E →L[ℝ] ℝ)) (w : Fin 3 → Fin 3 → ℝ)
    (x : E) : (∑ i, ∑ j, w i j • L i j) x = ∑ i, ∑ j, w i j * L i j x := by
  simp [Fin.sum_univ_three]

/-- **Symmetry of the curvature-potential jet:** in `⋆`-coordinates of an orthonormal frame,
`a ↦ ∇_X (W (U₀ a))(p)` is a symmetric matrix. -/
theorem starCoord_nabla_potential_symm (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I p) (e c : Fin 3) :
    starCoord (⇑b) ((LeviCivita g).alternating 2 (fun y => metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b c) y)) p X) e =
      starCoord (⇑b) ((LeviCivita g).alternating 2 (fun y => metricTwoFormCurvaturePotential g y
        (radialHeatLeadingSection g p (starBasis b e) y)) p X) c := by
  let σ : Fin 3 → ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ := fun d y =>
    metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p (starBasis b d) y)
  have hσ : ∀ d, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, σ d y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p := fun d =>
    (metricTwoFormCurvaturePotential g).contMDiff.contMDiffAt.clm_bundle_apply
      (radialHeatLeadingSection_contMDiffAt g p (starBasis b d))
  have hE (w : TangentSpace I p) :
      ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p w)) p := by
    obtain ⟨U, hU, _, hh⟩ := radialTransportSection_contMDiffOn g p w
    exact hh.contMDiffAt hU
  have hz (w : TangentSpace I p) : LeviCivita g (radialTransportSection g p w) p X = 0 :=
    radialTransportSection_nabla_center_zero g p w X ((hE w).mdifferentiableAt (by simp))
  have hc (w : TangentSpace I p) : radialTransportSection g p w p = w :=
    radialTransportSection_center g p w (0 : TangentSpace I p)
      (by simpa only [norm_zero] using radialRadius_pos g p)
  let φ : Fin 3 → Fin 3 → Fin 3 → M → ℝ := fun d i j y =>
    σ d y ![radialTransportSection g p (b i) y, radialTransportSection g p (b j) y]
  have hφ : ∀ d i j, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ d i j) p := fun d i j =>
    (eta_twoForm_eval_contMDiff (hσ d) (hE (b i)) (hE (b j))).mdifferentiableAt (by simp)
  have hnab : ∀ d i j, (LeviCivita g).alternating 2 (σ d) p X ![b i, b j] =
      mvfderiv I (φ d i j) p X := by
    intro d i j
    have h := eta_twoForm_eval_mvfderiv (LeviCivita g) ((hσ d).mdifferentiableAt (by simp))
      ((hE (b i)).mdifferentiableAt (by simp)) ((hE (b j)).mdifferentiableAt (by simp)) X
    rw [hz, hz, hc, hc, (σ d p).map_coord_zero 0 rfl, (σ d p).map_coord_zero 1 rfl,
      add_zero, add_zero] at h
    exact h.symm
  have hex : ∀ d i j, ∃ L : E →L[ℝ] ℝ,
      HasFDerivAt (fun z : E => φ d i j (expMap g p z)) L 0 ∧
        ∀ Y : TangentSpace I p, L Y = mvfderiv I (φ d i j) p Y :=
    fun d i j => exists_hasFDerivAt_expMap_eq_mvfderiv g (hφ d i j)
  choose L hL hLeq using hex
  have hsum : ∀ (d f : Fin 3), HasFDerivAt
      (fun z : E => ∑ i, ∑ j, eps3 i j f * φ d i j (expMap g p z))
      (∑ i, ∑ j, eps3 i j f • L d i j) 0 := by
    intro d f
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (hL d i j).const_mul (eps3 i j f)
  have he0 := expMap_contMDiffAt_infty_of_norm_lt_radius g p (w := 0)
    (by simpa only [norm_zero] using expMapC2Radius_pos g p)
  have heD : ∀ᶠ z : E in 𝓝 0, expMap g p z ∈ radialTransportSectionDomain g p :=
    he0.continuousAt.preimage_mem_nhds ((radialTransportSectionDomain_isOpen g p).mem_nhds (by
      change expMap g p (0 : TangentSpace I p) ∈ radialTransportSectionDomain g p
      rw [expMap_zero]
      exact mem_radialTransportSectionDomain_self g p))
  have heq : (fun z : E => ∑ i, ∑ j, eps3 i j e * φ c i j (expMap g p z)) =ᶠ[𝓝 0]
      (fun z : E => ∑ i, ∑ j, eps3 i j c * φ e i j (expMap g p z)) := by
    filter_upwards [heD] with z hz
    exact eta_potential_frame_symm g p b hON (expMap g p z) hz e c
  have huniq := (hsum c e).unique ((hsum e c).congr_of_eventuallyEq heq)
  have hX := congrArg (fun L' : E →L[ℝ] ℝ => L' X) huniq
  have key : ∑ i, ∑ j, eps3 i j e * mvfderiv I (φ c i j) p X =
      ∑ i, ∑ j, eps3 i j c * mvfderiv I (φ e i j) p X := by
    have h1 := eta_clm_sum_apply (L c) (fun i j => eps3 i j e) X
    have h2 := eta_clm_sum_apply (L e) (fun i j => eps3 i j c) X
    simp only [hLeq] at h1 h2
    exact h1.symm.trans (hX.trans h2)
  change starCoord (⇑b) ((LeviCivita g).alternating 2 (σ c) p X) e =
    starCoord (⇑b) ((LeviCivita g).alternating 2 (σ e) p X) c
  simp only [starCoord, hnab]
  rw [key]

end PotentialSymmetry

end IndexTheory
