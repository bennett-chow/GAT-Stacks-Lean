import RicciFlow.VolumeDichotomy.AmbientRankOneJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth global representatives of the local curvature-line projector

Cutting off the genuine spectral projection in matrix space produces a global
smooth matrix map agreeing with it near the simple-top spectral center. Composing
with geometric matrix fields requires no common spectral patch.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf _

/-- A smooth global extension of the top-line projection exists near every
matrix in the open simple-top spectral domain. Values away from the neighborhood are only
an extension; the equality is to the actual canonical projector. -/
theorem exists_smooth_topLineProjection_germ {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) :
    ∃ G : Mat → Mat, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 A₀] topLineProjection := by
  have hn : simpleTopProjectionDomain ∈ 𝓝 A₀ :=
    isOpen_interior.mem_nhds h₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let c : ContDiffBump A₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let G : Mat → Mat := fun A => c A • topLineProjection A
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro A
    by_cases hA : A ∈ tsupport c
    · have hdist : dist A A₀ ≤ r / 2 := by
        simpa only [c.tsupport_eq, Metric.mem_closedBall, c] using hA
      have hdom := hball (Metric.mem_ball.mpr (hdist.trans_lt (by linarith)))
      exact c.contDiff.contDiffAt.smul ((interior_subset hdom).1.of_le (by simp))
    · have hz : G =ᶠ[𝓝 A] fun _ => (0 : Mat) := by
        filter_upwards [(isClosed_closure : IsClosed (tsupport (c : Mat → ℝ))).isOpen_compl.mem_nhds
          hA] with B hB
        change c B • topLineProjection B = 0
        rw [image_eq_zero_of_notMem_tsupport hB, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨G, hG, ?_⟩
  filter_upwards [c.eventuallyEq_one] with A hA
  simp only [G, hA, Pi.one_apply, one_smul]

/-- A fixed smooth representative in matrix space. The proof parameter only
selects the extension, and all local values are fixed by the genuine projector. -/
def smoothTopLineGerm {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) : Mat → Mat :=
  (exists_smooth_topLineProjection_germ h₀).choose

theorem smoothTopLineGerm_contDiff {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) :
    ContDiff ℝ ∞ (smoothTopLineGerm h₀) :=
  (exists_smooth_topLineProjection_germ h₀).choose_spec.1

theorem smoothTopLineGerm_eventuallyEq {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) :
    smoothTopLineGerm h₀ =ᶠ[𝓝 A₀] topLineProjection :=
  (exists_smooth_topLineProjection_germ h₀).choose_spec.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
private abbrev Field := SmoothTangentField (I := I) (M := M)
private def entryMap (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- A globally smooth lowered tensor representing the actual projector germ;
there is no spectral range condition on the geometric matrix field. -/
def loweredTopLineGerm (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M)) (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) : Tensor0SField (I := I) (M := M) ∞ 2 :=
  lowerHorizontalCoefficients g e (fun x i j => smoothTopLineGerm h₀ (A x) i j)
    (fun i j => (((entryMap i j).contDiff.comp
      (smoothTopLineGerm_contDiff h₀)).contMDiff.comp hA))

omit [CompleteSpace E] [T2Space M] in
theorem loweredTopLineGerm_apply (g : SmoothRiemannianMetric I M)
    (e : Fin 3 → Field (I := I) (M := M)) (A : M → Mat) (hA : ContMDiff I 𝓘(ℝ, Mat) ∞ A)
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain) (x : M) (X Y : TangentSpace I x) :
    loweredTopLineGerm g e A hA h₀ x ![X,Y] =
      ∑ i, ∑ j, smoothTopLineGerm h₀ (A x) i j *
        ((g.inner x (e i x) X) * (g.inner x (e j x) Y)) := by
  exact lowerHorizontalCoefficients_apply g e _ _ x X Y



omit [T2Space M] in
/-- Convergence at the centers supplies an actual neighborhood at each
sufficiently late center. Those neighborhoods may vary with the index. -/
theorem smoothTopLineGerm_comp_eventually_actual
    (A : ℕ → M → Mat) (hA : ∀ n, Continuous (A n)) (x : ℕ → M)
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hlim : Tendsto (fun n => A n (x n)) atTop (𝓝 A₀)) :
    ∀ᶠ n in atTop, (fun y => smoothTopLineGerm h₀ (A n y)) =ᶠ[𝓝 (x n)]
      (fun y => topLineProjection (A n y)) := by
  let U : Set Mat := interior {B | smoothTopLineGerm h₀ B = topLineProjection B}
  have hu : A₀ ∈ U :=
    mem_interior_iff_mem_nhds.mpr (smoothTopLineGerm_eventuallyEq h₀)
  filter_upwards [hlim.eventually (isOpen_interior.mem_nhds hu)] with n hn
  filter_upwards [(hA n).continuousAt.eventually (isOpen_interior.mem_nhds hn)] with y hy
  exact (interior_subset (s := {B : Mat |
    smoothTopLineGerm h₀ B = topLineProjection B})) hy

omit [CompleteSpace E] [T2Space M] in
/-- The constructed global smooth tensors represent the actual top-line
projector on varying neighborhoods of the centers, with no common range
hypothesis on any of the matrix fields. -/
theorem loweredTopLineGerm_eventually_actual
    (g : ℕ → SmoothRiemannianMetric I M)
    (e : ℕ → Fin 3 → Field (I := I) (M := M))
    (A : ℕ → M → Mat) (hA : ∀ n, ContMDiff I 𝓘(ℝ, Mat) ∞ (A n)) (x : ℕ → M)
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hlim : Tendsto (fun n => A n (x n)) atTop (𝓝 A₀)) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 (x n), ∀ u w : TangentSpace I y,
      loweredTopLineGerm (g n) (e n) (A n) (hA n) h₀ y ![u,w] =
        ∑ i, ∑ j, topLineProjection (A n y) i j *
          ((g n).inner y (e n i y) u * (g n).inner y (e n j y) w) := by
  filter_upwards [smoothTopLineGerm_comp_eventually_actual A
    (fun n => (hA n).continuous) x h₀ hlim] with n hn
  filter_upwards [hn] with y hy
  intro u w
  rw [loweredTopLineGerm_apply, hy]

omit [CompleteSpace E] [T2Space M] in
/-- Explicit existence of globally smooth two-tensor representatives of the
actual local spectral projector at every sufficiently late center. -/
theorem exists_smooth_loweredTopLine_germs
    (g : ℕ → SmoothRiemannianMetric I M)
    (e : ℕ → Fin 3 → Field (I := I) (M := M))
    (A : ℕ → M → Mat) (hA : ∀ n, ContMDiff I 𝓘(ℝ, Mat) ∞ (A n)) (x : ℕ → M)
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hlim : Tendsto (fun n => A n (x n)) atTop (𝓝 A₀)) :
    ∃ P : ℕ → Tensor0SField (I := I) (M := M) ∞ 2,
      ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 (x n), ∀ u w : TangentSpace I y,
        P n y ![u,w] = ∑ i, ∑ j, topLineProjection (A n y) i j *
          ((g n).inner y (e n i y) u * (g n).inner y (e n j y) w) :=
  ⟨fun n => loweredTopLineGerm (g n) (e n) (A n) (hA n) h₀,
    loweredTopLineGerm_eventually_actual g e A hA x h₀ hlim⟩



/-- Applying the derivative of the smooth representative to any vanishing
matrix jet gives a vanishing matrix jet at centers tending to the spectral center. -/
theorem smoothTopLineGerm_applied_jet_tendsto_zero {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    {B D : ℕ → Mat} (hB : Tendsto B atTop (𝓝 A₀))
    (hD : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => fderiv ℝ (smoothTopLineGerm h₀) (B n) (D n)) atTop (𝓝 0) := by
  have hc := ((smoothTopLineGerm_contDiff h₀).contDiffAt.continuousAt_fderiv
    (by simp)).tendsto.comp hB
  have he : ContinuousAt (fun p : (Mat →L[ℝ] Mat) × Mat => p.1 p.2)
      (fderiv ℝ (smoothTopLineGerm h₀) A₀, 0) :=
    continuousAt_fst.clm_apply continuousAt_snd
  simpa [Function.comp_def] using he.tendsto.comp (hc.prodMk_nhds hD)

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
/-- The genuine curvature jets produce the matrix-valued directional jets of
the smooth representative without requiring any spectral range hypothesis. -/
theorem smoothTopLineGerm_horizontal_jet_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → Field (I := I) (M := M))
    (Y : ℕ → Fin 3 → Field (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0))
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 A₀)) :
    Tendsto (fun n => mvfderiv (I := I)
      (fun y => smoothTopLineGerm h₀ (horizontalHodgeSectionalMatrix (g n) (Y n) y))
        (x n) (X n (x n))) atTop (𝓝 0) := by
  have hD := horizontalHodgeSectionalMatrix_derivative_matrix_tendsto_zero
    g X v Y x hframe hsync hX hB hjet hradial
  have h := smoothTopLineGerm_applied_jet_tendsto_zero h₀ hmatrix hD
  apply h.congr
  intro n
  have hc := mvfderiv_comp_apply (x n)
    ((smoothTopLineGerm_contDiff h₀).differentiable (by simp)).differentiableAt.mdifferentiableAt
    ((horizontalHodgeSectionalMatrix_contMDiffAt (g n) (Y n) (x n)).mdifferentiableAt (by simp))
    (X n (x n))
  rw [mvfderiv_eq_fderiv] at hc
  exact hc.symm



/-- Scalar entry derivatives of the globally smooth spectral representative. -/
theorem smoothTopLineGerm_entry_jet_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → Field (I := I) (M := M))
    (Y : ℕ → Fin 3 → Field (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0))
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 A₀)) (i j : Fin 3) :
    Tendsto (fun n => mvfderiv (I := I)
      (fun y => smoothTopLineGerm h₀ (horizontalHodgeSectionalMatrix (g n) (Y n) y) i j)
        (x n) (X n (x n))) atTop (𝓝 0) := by
  have h := smoothTopLineGerm_horizontal_jet_tendsto_zero
    g X v Y x hframe hsync hX hB hjet hradial h₀ hmatrix
  have he := ((entryMap i j).continuous.tendsto 0).comp h
  apply (show Tendsto (fun n => entryMap i j
    (mvfderiv (I := I) (fun y => smoothTopLineGerm h₀
      (horizontalHodgeSectionalMatrix (g n) (Y n) y)) (x n) (X n (x n))))
      atTop (𝓝 0) from by simpa only [Function.comp_def, map_zero] using he).congr
  intro n
  have hf := ((smoothTopLineGerm_contDiff h₀).differentiable
    (by simp)).differentiableAt.mdifferentiableAt.comp (x n)
    ((horizontalHodgeSectionalMatrix_contMDiffAt (g n) (Y n) (x n)).mdifferentiableAt (by simp))
  have hc := mvfderiv_comp_apply
    (f := fun y => smoothTopLineGerm h₀ (horizontalHodgeSectionalMatrix (g n) (Y n) y))
    (g := entryMap i j) (x n) (entryMap i j).mdifferentiableAt hf (X n (x n))
  rw [mvfderiv_eq_fderiv, (entryMap i j).fderiv] at hc
  exact hc.symm

/-- The finite prefix is irrelevant: contractivity need only hold eventually
at the evaluation points. No connection-contraction convergence is assumed. -/
theorem adapted_projector_nabla_norm_tendsto_zero_eventual
    (g : ℕ → SmoothRiemannianMetric I M)
    (A : ℕ → Tensor0SField (I := I) (M := M) ∞ 2)
    (frame : ℕ → Fin 4 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hframe : ∀ n i, basis n i = frame n i (x n))
    (horth : ∀ n i j, (g n).inner (x n) (basis n i) (basis n j) = if i = j then 1 else 0)
    (hnormal : ∀ n w, A n (x n) ![frame n 0 (x n), w] = 0 ∧
      A n (x n) ![w, frame n 0 (x n)] = 0)
    (hcontract : ∀ᶠ n in atTop, ∀ u v, |A n (x n) ![u, v]| ≤
      tangentMetricNorm (g n) (x n) u * tangentMetricNorm (g n) (x n) v)
    (hsync : ∀ n d i, i ≠ 0 → ∃ a : ℝ,
      metricCov (g n) (fun y => frame n i y) (x n) (frame n d (x n)) =
        a • frame n 0 (x n))
    (hcoeff : ∀ d i j, Tendsto (fun n => mvfderiv (I := I)
      (fun y => A n y ![frame n i y, frame n j y]) (x n) (frame n d (x n))) atTop (𝓝 0))
    (hradial : ∀ d, Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => frame n 0 y) (x n) (frame n d (x n)))) atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (A n) (x n)))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcontract
  let A' : ℕ → Tensor0SField (I := I) (M := M) ∞ 2 :=
    fun n => if N ≤ n then A n else 0
  have hn' (n) (w : TangentSpace I (x n)) :
      A' n (x n) ![frame n 0 (x n), w] = 0 ∧
        A' n (x n) ![w, frame n 0 (x n)] = 0 := by
    by_cases hn : N ≤ n
    · simpa only [A', ite_eq_left hn] using hnormal n w
    · simp [A', hn]
  have hcon' (n) (u v : TangentSpace I (x n)) : |A' n (x n) ![u,v]| ≤
      tangentMetricNorm (g n) (x n) u * tangentMetricNorm (g n) (x n) v := by
    by_cases hn : N ≤ n
    · simpa only [A', ite_eq_left hn] using hN n hn u v
    · have hz : A' n (x n) ![u,v] = 0 := by simp [A', hn]
      rw [hz, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc' (d i j : Fin 4) : Tendsto (fun n => mvfderiv (I := I)
      (fun y => A' n y ![frame n i y, frame n j y]) (x n) (frame n d (x n)))
        atTop (𝓝 0) := by
    apply (hcoeff d i j).congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [A', ite_eq_left hn]
  have h := adapted_projector_nabla_norm_tendsto_zero g A' frame x basis hframe horth
    hn' hcon' hsync hc' hradial
  apply h.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [A', ite_eq_left hn]



/-- Intrinsic ambient convergence for genuine smooth projector germs, allowing
the orthonormal and spectral neighborhoods to vary with the center. The only
spectral input is convergence of the actual sectional matrices at the centers. -/
theorem loweredTopLineGerm_nabla_norm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hON : ∀ n, ∀ᶠ y in 𝓝 (x n), HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y)
    (basis : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
    (hbasis : ∀ n i, basis n i = normalHorizontalFrame (v n) (Y n) i (x n))
    (hsync : ∀ n d, SynchronousHorizontalAlongAt (g n)
      (normalHorizontalFrame (v n) (Y n) d) (v n) (Y n) (x n))
    (hradial : ∀ d, Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n)
        (normalHorizontalFrame (v n) (Y n) d (x n)))) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    {A₀ : Mat} (h₀ : A₀ ∈ simpleTopProjectionDomain)
    (hmatrix : Tendsto (fun n => horizontalHodgeSectionalMatrix (g n) (Y n) (x n))
      atTop (𝓝 A₀)) :
    Tendsto (fun n => Real.sqrt (normSq0S (g n) (x n) 3
      (metricNabla0S (g n) (loweredTopLineGerm (g n) (Y n)
        (horizontalHodgeSectionalMatrix (g n) (Y n))
        (fun y => horizontalHodgeSectionalMatrix_contMDiffAt (g n) (Y n) y) h₀)
          (x n))))
        atTop (𝓝 0) := by
  let C := fun n => horizontalHodgeSectionalMatrix (g n) (Y n)
  have hC (n) : ContMDiff I 𝓘(ℝ, Mat) ∞ (C n) :=
    fun y => horizontalHodgeSectionalMatrix_contMDiffAt (g n) (Y n) y
  let A := fun n => loweredTopLineGerm (g n) (Y n) (C n) (hC n) h₀
  let frame := fun n => normalHorizontalFrame (v n) (Y n)
  have hON0 (n) := (hON n).self_of_nhds
  have horth (n) (i j : Fin 4) :
      (g n).inner (x n) (basis n i) (basis n j) = if i = j then 1 else 0 := by
    rw [hbasis, hbasis]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hON0 n).1
    · rename_i j
      have hz : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [normalHorizontalFrame, hz] using
        ((g n).symm (x n) (v n (x n)) (Y n _ (x n))).trans ((hON0 n).2.1 _)
    · simpa [normalHorizontalFrame] using (hON0 n).2.1 _
    · simpa [normalHorizontalFrame] using (hON0 n).2.2 _ _
  have hleft (n) (y) (hy : HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y)
      (w : TangentSpace I y) : A n y ![v n y,w] = 0 := by
    simp [A, loweredTopLineGerm_apply, hy.2.1]
  have hright (n) (y) (hy : HorizontalOrthonormalFrameAt (g n) (v n) (Y n) y)
      (w : TangentSpace I y) : A n y ![w,v n y] = 0 := by
    simp [A, loweredTopLineGerm_apply, hy.2.1]
  have hlocal := smoothTopLineGerm_comp_eventually_actual C
    (fun n => (hC n).continuous) x h₀ hmatrix
  have hcon : ∀ᶠ n in atTop, ∀ u w : TangentSpace I (x n), |A n (x n) ![u,w]| ≤
      tangentMetricNorm (g n) (x n) u * tangentMetricNorm (g n) (x n) w := by
    have hd : ∀ᶠ n in atTop, C n (x n) ∈ simpleTopProjectionDomain :=
      hmatrix.eventually (isOpen_interior.mem_nhds (h₀))
    filter_upwards [hlocal, hd] with n hn hdn
    intro u w
    have hc := loweredTopLine_contraction (g n) (Y n) (fun _ => C n (x n))
      contMDiff_const (fun _ => hdn) (x n) ((hON0 n).2.2) u w
    rw [loweredTopLine_apply] at hc
    change |loweredTopLineGerm (g n) (Y n) (C n) (hC n) h₀ (x n) ![u,w]| ≤ _
    rw [loweredTopLineGerm_apply, hn.eq_of_nhds]
    exact hc
  have hu (n) (d) : tangentMetricNorm (g n) (x n) (frame n d (x n)) ≤ 1 := by
    change Real.sqrt _ ≤ 1
    rw [← hbasis, horth]
    norm_num
  have hzero (d i j : Fin 4)
      (hz : ∀ n, ∀ᶠ y in 𝓝 (x n), A n y ![frame n i y,frame n j y] = 0) :
      Tendsto (fun n => mvfderiv (I := I)
        (fun y => A n y ![frame n i y,frame n j y]) (x n) (frame n d (x n))) atTop (𝓝 0) := by
    have he (n) : mvfderiv (I := I)
        (fun y => A n y ![frame n i y,frame n j y]) (x n) (frame n d (x n)) = 0 := by
      rw [mvfderiv_eventuallyEq_congr (frame n d (x n)) (hz n), mvfderiv_const]
      rfl
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hc (d i j : Fin 4) : Tendsto (fun n => mvfderiv (I := I)
      (fun y => A n y ![frame n i y,frame n j y]) (x n) (frame n d (x n))) atTop (𝓝 0) := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · apply hzero
      intro n
      exact (hON n).mono fun y hy => hleft n y hy _
    · apply hzero
      intro n
      exact (hON n).mono fun y hy => hleft n y hy _
    · apply hzero
      intro n
      exact (hON n).mono fun y hy => hright n y hy _
    · rename_i i j
      apply (smoothTopLineGerm_entry_jet_tendsto_zero g (fun n => frame n d) v Y x
        hON0 (fun n => hsync n d) (fun n => hu n d) hB hjet (hradial d) h₀ hmatrix i j).congr'
      filter_upwards [] with n
      apply (mvfderiv_eventuallyEq_congr (frame n d (x n)) ?_).symm
      filter_upwards [hON n] with y hyON
      simp [frame, normalHorizontalFrame, A, loweredTopLineGerm_apply, C, hyON.2.2, mul_ite]
  apply adapted_projector_nabla_norm_tendsto_zero_eventual g A frame x basis hbasis horth
  · intro n w
    exact ⟨hleft n (x n) (hON0 n) w, hright n (x n) (hON0 n) w⟩
  · exact hcon
  · intro n d i hi
    cases i using Fin.cases
    · exact (hi rfl).elim
    · exact ⟨_, hsync n d _⟩
  · exact hc
  · exact hradial

end RicciFlow.VolumeDichotomy
