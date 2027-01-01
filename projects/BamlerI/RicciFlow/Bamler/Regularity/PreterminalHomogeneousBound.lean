/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PointedKernelLower
import RicciFlow.Analysis.Parabolic.Moser.GeometricMeanValue
import RicciFlow.Geometry.Flow.RicciFlow.InitialBallCurvature
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
import RicciFlow.Bamler.Entropy.HomogeneousEvolution
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Bamler.Regularity.EntropyClosedCompactness
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl

/-!
# Strict-preterminal control of the original homogeneous entropy memory

The same actual kernel's positive density floor bounds local heat mass on the
original compact manifolds. Their complete terminal metrics supply the geometric
mean-value estimate. One further subsequence works before all spatial balls,
strict-preterminal windows, cuts and nonnegative continuous data. This is a
strict-preterminal dependency in dimensions at least two; no terminal face or
full original-reference entropy propagation is asserted.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Curvature
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section Local
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [PreconnectedSpace M] in
/-- Direct original-volume pairing; no pullback or completeness is involved. -/
private theorem local_heat_mass_le_of_floor
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {T η s m : ℝ}
    (hK : IsEvolvingHeatKernel g (-T) 0 K) (hη : η ∈ Ico (-T) 0)
    (hs : s ∈ Ioo (-T) 0) (hηs : η ≤ s) (p : M) (hm : 0 < m)
    (A : Set M) (hA : MeasurableSet A) (hfloor : ∀ x ∈ A, m ≤ K p 0 x s)
    (f : M → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x in A, ENNReal.ofReal (kernelEvolution g K η f s x)
      ∂riemannianVolumeMeasure I M (g s)) ≤
      (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (kernelEvolution g K η f 0 p) := by
  let u := kernelEvolution g K η f
  have hu0 (x : M) : 0 ≤ u s x :=
    Pseudolocality.kernelEvolution_nonneg g hK hη.1 hηs hs.2.le hf0 x
  have hu : Continuous (u s) := (hK.solvesContinuousData η hη f hf).continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨⟨hηs, hs.2.le⟩, mem_univ x⟩)
  have hw0 (x : M) : 0 ≤ K p 0 x s * u s x :=
    mul_nonneg (hK.positive s 0 hs.1.le hs.2 le_rfl p x).le (hu0 x)
  have hwi := hK.integrableEarlier s 0 hs.1.le hs.2 le_rfl p (u s) hu
  dsimp only [sliceVolume] at hwi
  have hmass : (∫⁻ x, ENNReal.ofReal (K p 0 x s * u s x)
      ∂riemannianVolumeMeasure I M (g s)) = ENNReal.ofReal (u 0 p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0)]
    congr 1
    have hh := Pseudolocality.terminalDensity_heat_mass hK le_rfl hη
      (show -s ∈ Ioc 0 (0 - η) from
        ⟨neg_pos.mpr hs.2, by simpa only [zero_sub] using neg_le_neg hηs⟩) hf p
    simpa only [Pseudolocality.terminalDensity, zero_sub, neg_neg, u, sliceVolume] using hh
  have hmul : ENNReal.ofReal m * (∫⁻ x in A, ENNReal.ofReal (u s x)
      ∂riemannianVolumeMeasure I M (g s)) ≤ ENNReal.ofReal (u 0 p) := by
    calc
      _ = ∫⁻ x in A, ENNReal.ofReal m * ENNReal.ofReal (u s x)
          ∂riemannianVolumeMeasure I M (g s) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (K p 0 x s * u s x)
          ∂riemannianVolumeMeasure I M (g s) := by
        apply setLIntegral_mono' hA
        intro x hx
        rw [ENNReal.ofReal_mul' (hu0 x)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfloor x hx)) _
      _ ≤ ∫⁻ x, ENNReal.ofReal (K p 0 x s * u s x)
          ∂riemannianVolumeMeasure I M (g s) :=
        lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ = _ := hmass
  have hh := mul_le_mul_right hmul (ENNReal.ofReal m)⁻¹
  rw [ENNReal.inv_mul_cancel_left (ne_of_gt (ENNReal.ofReal_pos.mpr hm))
    ENNReal.ofReal_ne_top] at hh
  exact hh

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [PreconnectedSpace M] in
/-- The local Ricci-flow metric comparison uses only curvature in the same fixed region. -/
private theorem local_reference_geometry
    {g : ℝ → SmoothRiemannianMetric I M} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc (-T) 0))
    (Ω : Set M) (hcap : ∀ s ∈ Icc (-T) 0, ∀ x ∈ Ω, curvDerivNorm 0 (g s) x ≤ C) :
    let κ := (Module.finrank ℝ E : ℝ)^2 * C
    let Λ := Real.exp (2 * κ * T)
    1 ≤ Λ ∧
      (∀ s ∈ Icc (-T) 0, ∀ x ∈ Ω, ∀ w : TangentSpace I x,
        (g 0).inner x w w ≤ Λ * (g s).inner x w w) ∧
      (∀ s ∈ Icc (-T) 0, ∀ x ∈ Ω, ∀ w : TangentSpace I x,
        (g s).inner x w w ≤ Λ * (g 0).inner x w w) ∧
      ricciBoundedBelowOn (g 0) Ω (-κ) ∧
      (∀ s ∈ Ioo (-T) 0, ∀ x ∈ Ω,
        |(1/2) * traceTimeDerivMetric I g s x| ≤ κ) := by
  let κ := (Module.finrank ℝ E : ℝ)^2 * C
  have hκ : 0 ≤ κ := mul_nonneg (sq_nonneg _) hC
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed (-T) 0 (by linarith)) :=
    { base.metric := g }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc (by linarith))
  have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have hc : ∀ s ∈ Icc (-T) 0, ∀ x ∈ Ω,
      RicciFlow.Pseudolocality.curvatureNorm (g s) x ≤ C := by
    intro s hs x hx
    simpa only [RicciFlow.Pseudolocality.curvatureNorm,
      curvDerivNorm_zero_eq_sqrt_normSq] using hcap s hs x hx
  have hcmp (s : ℝ) (hs : s ∈ Icc (-T) 0) (t : ℝ) (ht : t ∈ Icc (-T) 0)
      (x : M) (hx : x ∈ Ω) (w : TangentSpace I x) :
      (g s).inner x w w ≤ Real.exp (2 * κ * T) * (g t).inner x w w := by
    have hh := metric_inner_le_exp_of_local_curvature S hS (Subset.refl _)
      (Subset.refl _) hc hs ht hx w
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩)
      (mul_nonneg (by norm_num) hκ)
  refine ⟨Real.one_le_exp (by positivity),
    fun s hs x hx w => hcmp 0 hzero s hs x hx w,
    fun s hs x hx w => hcmp s hs 0 hzero x hx w, ?_, ?_⟩
  · intro x hx w
    have h := (ricci_quadratic_form_le_dim_sq_rm S 0 x w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc 0 hzero x hx)
        (sq_nonneg _)) (metric_inner_self_nonneg _ _ _))
    simpa only [neg_mul] using (abs_le.mp h).1
  · intro s hs x hx
    have hpde := fun y v w => (hflow.equation s ⟨hs.1.le, hs.2.le⟩ y v w).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
    have he : (1/2 : ℝ) * (-2 * metricScalarAt (g s) x) = -metricScalarAt (g s) x := by ring
    rw [he, abs_neg]
    exact (abs_scalar_le_curvDerivNorm (g s) x).trans
      (mul_le_mul_of_nonneg_left (hcap s ⟨hs.1.le, hs.2.le⟩ x hx) (sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] in
/-- A local kernel floor, actual curvature and a noncollapse number imply the
pointwise bound for every continuous nonnegative datum and every earlier cut. -/
private theorem homogeneous_bound_of_local_geometry
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T C r t η m V : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc (-T) 0))
    (hK : IsEvolvingHeatKernel g (-T) 0 K) (p o : M)
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : t ∈ Ioo (-T) 0)
    (hbuffer : -T < t - 4 * r ^ 2) (hη : η ∈ Ico (-T) 0) (hηt : η < t - 4 * r ^ 2)
    (hm : 0 < m) (hV : 0 < V)
    (hvol : V * r ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M (g 0)).real (riemannianBallOf (g 0) o r))
    (hcurv : ∀ s ∈ Icc (-T) 0, ∀ x ∈ riemannianBallOf (g 0) o (4 * r),
      curvDerivNorm 0 (g s) x ≤ C)
    (hfloor : ∀ s ∈ Icc (t - 4 * r ^ 2) t, ∀ x ∈ riemannianBallOf (g 0) o (2 * r),
      m ≤ K p 0 x s)
    (f : M → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (kernelEvolution g K η f t o) ≤
      ENNReal.ofReal (4 * geometricMeanValueConstant (Module.finrank ℝ E)
        (Real.exp (2 * ((Module.finrank ℝ E : ℝ)^2*C) * T))
        ((Module.finrank ℝ E : ℝ)^2*C) ((Module.finrank ℝ E : ℝ)^2*C) 0 /
          (V * r ^ Module.finrank ℝ E * m)) *
        ENNReal.ofReal (kernelEvolution g K η f 0 p) := by
  let κ := (Module.finrank ℝ E : ℝ)^2*C
  let Λ := Real.exp (2*κ*T)
  let G := geometricMeanValueConstant (Module.finrank ℝ E) Λ κ κ 0
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hΛ : 0 < Λ := Real.exp_pos _
  have hG : 0 < G := geometricMeanValueConstant_pos _ hΛ _ _ _
  have hball : riemannianBallOf (g 0) o (2*r) ⊆ riemannianBallOf (g 0) o (4*r) :=
    fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨hΛ1, hlo, hup, hRic, hrate⟩ := local_reference_geometry hT hC hflow
    (riemannianBallOf (g 0) o (4*r)) hcurv
  have htime : Icc (t-4*r^2) t ⊆ Icc (-T) 0 :=
    Icc_subset_Icc hbuffer.le ht.2.le
  let u := kernelEvolution g K η f
  have hsm := (hK.smoothPositiveTimeData η hη f hf).mono
    (show Icc (t-4*r^2) t ×ˢ riemannianBallOf (g 0) o (2*r) ⊆ Ioc η 0 ×ˢ univ from
      fun z hz => ⟨⟨hηt.trans_le hz.1.1, hz.1.2.trans ht.2.le⟩, mem_univ _⟩)
  have hu0 (s : ℝ) (hs : s ∈ Icc (t-4*r^2) t) (x : M) : 0 ≤ u s x :=
    Pseudolocality.kernelEvolution_nonneg g hK hη.1 (hηt.le.trans hs.1)
      (hs.2.trans ht.2.le) hf0 x
  have hmv := geometric_local_mean_value (g 0) (RiemannianMetricComplete.of_compact _) hn
    g o hr (show r^2 ≤ (1:ℝ) by nlinarith) hΛ1 hκ hκ (by norm_num : (0:ℝ) ≤ 0)
    hRic (hflow.metric_local_extension.mono htime) u (fun _ _ => 0) hsm
    (fun s hs x _ => hu0 s hs x)
    (fun s hs x hx w => hlo s (htime hs) x (hball hx) w)
    (fun s hs x hx w => hup s (htime hs) x (hball hx) w)
    (fun _ _ _ _ => by simp) (fun s hs x _ => by
      have he := (hK.solvesContinuousData η hη f hf).equation s
        ⟨hηt.trans hs.1, hs.2.trans ht.2⟩ x
      simp only [u, he.deriv, sliceLaplacian, sub_self, zero_mul, add_zero]
      exact le_rfl)
    (fun s hs x hx => hrate s ⟨hbuffer.trans hs.1, hs.2.trans ht.2⟩ x (hball hx))
  simp only [mul_one] at hmv
  have hmass (s : ℝ) (hs : s ∈ Icc (t-4*r^2) t) :
      (∫⁻ x in riemannianBallOf (g 0) o (2*r), ENNReal.ofReal (u s x)
        ∂riemannianVolumeMeasure I M (g s)) ≤
        (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (u 0 p) :=
    local_heat_mass_le_of_floor hK hη ⟨hbuffer.trans_le hs.1, hs.2.trans_lt ht.2⟩
      (hηt.le.trans hs.1) p hm _
      (isOpen_lt (continuous_riemannianEDist (g 0) o) continuous_const).measurableSet
      (hfloor s hs) f hf hf0
  have hspace : 0 < V * r ^ Module.finrank ℝ E := mul_pos hV (pow_pos hr _)
  have hden : 0 < r^2 * (V * r ^ Module.finrank ℝ E) := mul_pos (sq_pos_of_pos hr) hspace
  have hcoef : G / (r^2 * (riemannianVolumeMeasure I M (g 0)).real
        (riemannianBallOf (g 0) o r)) ≤ G / (r^2 * (V * r ^ Module.finrank ℝ E)) :=
    div_le_div_of_nonneg_left hG.le hden
      (mul_le_mul_of_nonneg_left hvol (sq_nonneg r))
  calc
    ENNReal.ofReal (u t o) ≤ _ := hmv
    _ ≤ ENNReal.ofReal (G / (r^2*(V*r^Module.finrank ℝ E))) *
        (ENNReal.ofReal (4*r^2) * ((ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (u 0 p))) := by
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
      calc
        _ ≤ ∫⁻ _s in Icc (t-4*r^2) t,
            (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (u 0 p) :=
          setLIntegral_mono' measurableSet_Icc hmass
        _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ,
          Real.volume_Icc, sub_sub_cancel]; rw [mul_comm]
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hm, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg hG.le hden.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hG.le hden.le) (by positivity))]
      congr 2
      change G / (r^2 * (V * r^Module.finrank ℝ E)) * (4*r^2) * m⁻¹ =
        4*G / (V * r^Module.finrank ℝ E * m)
      field_simp
end Local

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}

/-- A complete limit, actual source curvature caps and actual terminal volume
noncollapse yield a bound for the same homogeneous heat operator. The single
further subsequence precedes every ball/window, and each coefficient precedes
all terminal points, times, cuts and data. The source geometry is produced from
raw original-reference entropy in the canonical consumer. -/
theorem exists_preterminal_homogeneous_bound
    (L : ClosedPointedFlowLimit X g T hT)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    {B C : ℝ} (hC : 0 ≤ C)
    (hlimit : ∀ s ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow s) x 4 (metricRm04At (L.flow s) x) ≤ B)
    (hcurv : ∀ R : ℝ, 0 ≤ R → ∀ᶠ i in atTop, ∀ s ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
        curvDerivNorm 0 (g i s) x ≤ C)
    (hvol : ∀ R : ℝ, 0 ≤ R → ∃ V r₀ : ℝ, 0 < V ∧ 0 < r₀ ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
        ∀ r : ℝ, 0 < r → r ≤ r₀ → V * r ^ Module.finrank ℝ E ≤
          (riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric).real
            (riemannianBallOf (X.obj i).metric x r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, 0 ≤ R → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c d r : ℝ, c ≤ d → d < 0 → 0 < r → r ≤ r₀ → -T < c - 5*r^2 →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc c d,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq (φ j))).metric
            (X.obj (L.subseq (φ j))).basepoint R,
          ∀ η ∈ Ico (-T) 0, η ≤ t - 5*r^2 →
          ∀ f : (X.obj (L.subseq (φ j))).M → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
            ENNReal.ofReal (kernelEvolution (g (L.subseq (φ j))) (K (L.subseq (φ j))) η f t x) ≤
              ENNReal.ofReal A * ENNReal.ofReal (kernelEvolution (g (L.subseq (φ j)))
                (K (L.subseq (φ j))) η f 0 (X.obj (L.subseq (φ j))).basepoint) := by
  obtain ⟨φ, hφ, hfloors⟩ := L.exists_pointed_kernel_lower_bounds hflow K hK B hlimit
  refine ⟨φ, hφ, ?_⟩
  intro R hR
  obtain ⟨V, r₀, hV, hr₀, hv⟩ := hvol R hR
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, ?_⟩
  intro c d r hcd hd hr hrr₀ hbuffer
  have hrr : r ≤ r₀ := hrr₀.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_right _ _)
  have hR4 : 0 ≤ R+4 := by linarith
  have href (k : ℕ) : (L.metricConvergence.domain k).referenceMetric =
      (L.metricConvergence.domain k).limitMetric := by rw [L.canonical]; rfl
  obtain ⟨hcompact, k₀, hcapture⟩ :=
    Perelman.KappaSolutions.exists_pointed_inverse_distance_control
      L.metricConvergence href L.complete (R+4) hR4 1 zero_lt_one
  let Q := riemannianClosedBallOf L.space.metric L.space.basepoint ((1+1)*(R+4))
  let W := Icc (-d) (-(c-4*r^2)) ×ˢ Q
  have hW : IsCompact W := isCompact_Icc.prod hcompact
  have hsub : W ⊆ Ioo 0 T ×ˢ univ := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le (by linarith) hz.1.1,
      lt_of_le_of_lt hz.1.2 (by nlinarith [sq_nonneg r])⟩, mem_univ _⟩
  obtain ⟨m, hm, hfloor⟩ := hfloors W hW hsub
  let A := 4 * geometricMeanValueConstant (Module.finrank ℝ E)
    (Real.exp (2*((Module.finrank ℝ E : ℝ)^2*C)*T))
    ((Module.finrank ℝ E : ℝ)^2*C) ((Module.finrank ℝ E : ℝ)^2*C) 0 /
      (V*r^Module.finrank ℝ E*m)
  have hA : 0 < A := div_pos (mul_pos (by norm_num)
    (geometricMeanValueConstant_pos _ (Real.exp_pos _) _ _ _))
      (mul_pos (mul_pos hV (pow_pos hr _)) hm)
  refine ⟨A, hA, ?_⟩
  have hidx := L.strictMono.tendsto_atTop.comp hφ.tendsto_atTop
  filter_upwards [hfloor, hφ.tendsto_atTop.eventually (eventually_ge_atTop k₀),
    hidx.eventually (hcurv (R+4) hR4), hidx.eventually hv]
    with j hjfloor hjcapture hjcurv hjvol
  intro t ht x hx η hη hηt f hf hf0
  let i := L.subseq (φ j)
  have houter : riemannianBallOf (g i 0) x (4*r) ⊆
      riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (R+4) := by
    rw [hterminal]
    intro y hy
    have hh := ENNReal.add_lt_add_of_le_of_lt
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) hx hy
    rw [← ENNReal.ofReal_add hR (by positivity)] at hh
    exact ((riemannianEDistOf_triangle _ _ x y).trans_lt hh).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have houter2 : riemannianBallOf (g i 0) x (2*r) ⊆
      riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (R+4) :=
    fun _ hy => houter (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hactualfloor (s : ℝ) (hs : s ∈ Icc (t-4*r^2) t)
      (y : (X.obj i).M) (hy : y ∈ riemannianBallOf (g i 0) x (2*r)) :
      m ≤ K i (X.obj i).basepoint 0 y s := by
    obtain ⟨hytarget, hyinv⟩ := (hcapture (φ j) hjcapture).1 y (houter2 hy)
    have hh := hjfloor (-s, (L.maps.partialDiffeomorph (φ j)).symm y)
      ⟨⟨by linarith [ht.2, hs.2], by linarith [ht.1, hs.1]⟩, hyinv⟩
    have hinv : L.maps.map (φ j) ((L.maps.partialDiffeomorph (φ j)).symm y) = y :=
      (L.maps.partialDiffeomorph (φ j)).right_inv hytarget
    simpa only [neg_neg, hinv] using hh
  exact homogeneous_bound_of_local_geometry hT hC hn (hflow i) (hK i)
    (X.obj i).basepoint x hr hr1
    ⟨by nlinarith [ht.1, sq_nonneg r], ht.2.trans_lt hd⟩
    (by nlinarith [ht.1, sq_nonneg r]) hη (by nlinarith [sq_pos_of_pos hr]) hm hV
    (by simpa only [i, Function.comp_apply, hterminal] using hjvol x hx r hr hrr)
    (fun s hs y hy => hjcurv s hs y (houter hy)) hactualfloor f hf hf0

/-- The original-reference Nash datum is continuous and nonnegative, and its
same-kernel terminal heat budget is produced by the actual entropy evolution.
No later-reference entropy is substituted. -/
theorem exists_preterminal_original_memory_bound
    (L : ClosedPointedFlowLimit X g T hT) (hn : 2 ≤ Module.finrank ℝ E)
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    {ρ : ℝ} (hρ : ρ ≤ -T) {J : Set ℝ} (hwindow : Icc ρ 0 ⊆ J)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) J)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) J (K i))
    {B C : ℝ} (hC : 0 ≤ C)
    (hlimit : ∀ s ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow s) x 4 (metricRm04At (L.flow s) x) ≤ B)
    (hcurv : ∀ R : ℝ, 0 ≤ R → ∀ᶠ i in atTop, ∀ s ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
        curvDerivNorm 0 (g i s) x ≤ C)
    (hvol : ∀ R : ℝ, 0 ≤ R → ∃ V r₀ : ℝ, 0 < V ∧ 0 < r₀ ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
        ∀ r : ℝ, 0 < r → r ≤ r₀ → V * r ^ Module.finrank ℝ E ≤
          (riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric).real
            (riemannianBallOf (X.obj i).metric x r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, 0 ≤ R → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c d r : ℝ, c ≤ d → d < 0 → 0 < r → r ≤ r₀ → -T < c - 5*r^2 →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc c d,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq (φ j))).metric
            (X.obj (L.subseq (φ j))).basepoint R,
          ∀ η ∈ Ico (-T) 0, ρ < η → η ≤ t - 5*r^2 →
            ENNReal.ofReal (kernelEvolution (g (L.subseq (φ j))) (K (L.subseq (φ j))) η
              (fun y => -pointedNashEntropy (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ η y) t x) ≤
              ENNReal.ofReal A * ENNReal.ofReal
                (-pointedNashEntropy (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ 0
                  (X.obj (L.subseq (φ j))).basepoint) := by
  have hρ0 : ρ < 0 := lt_of_le_of_lt hρ (neg_lt_zero.mpr hT)
  have hsmall : Icc (-T) 0 ⊆ J := (Icc_subset_Icc hρ le_rfl).trans hwindow
  obtain ⟨φ, hφ, h⟩ := exists_preterminal_homogeneous_bound L hn hterminal
    (fun i => (hflow i).mono hsmall) K
    (fun i => hK i (-T) 0 (neg_lt_zero.mpr hT) hsmall) hC hlimit hcurv hvol
  refine ⟨φ, hφ, ?_⟩
  intro R hR
  obtain ⟨r₀, hr₀, h⟩ := h R hR
  refine ⟨r₀, hr₀, ?_⟩
  intro c d r hcd hd hr hrr hbuf
  obtain ⟨A, hA, he⟩ := h c d r hcd hd hr hrr hbuf
  refine ⟨A, hA, ?_⟩
  filter_upwards [he] with j hj
  intro t ht x hx η hη hρη hcut
  let i := L.subseq (φ j)
  let f : (X.obj i).M → ℝ := fun y => -pointedNashEntropy (g i) (K i) ρ η y
  have hKfull := hK i ρ 0 hρ0 hwindow
  have hf : Continuous f :=
    (pointedNashEntropy_contMDiff hKfull le_rfl hρη hη.2.le).continuous.neg
  have hf0 (y : (X.obj i).M) : 0 ≤ f y := by
    let D := RealTimeInterval.closed ρ 0 hρ0.le
    let S : SolutionOn (I := I) (M := (X.obj i).M) D := { base.metric := g i }
    have hS : IsSolutionOn S := ((hflow i).mono hwindow).isSolutionOn_of_ordConnected
      ordConnected_Icc hρ0 (fun _ h => h)
    have hg : MetricFamilyLocallySmoothOn (g i) ρ 0 :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn (hflow i).metric_local_extension hwindow
    have hN := pointedNashEntropy_nonpos S hS hKfull hg hη.2.le
      (fun s hs => show s ∈ D.regular from ⟨hs.1, hs.2.trans hη.2⟩)
      (fun s hs => show s ∈ D.carrier from ⟨hs.1, hs.2.trans hη.2.le⟩)
      (τ := η-ρ) ⟨sub_pos.mpr hρη, le_rfl⟩ y
    simpa only [f, S, SolutionOn.family_metric, sub_sub_cancel, neg_nonneg] using hN
  have hbudget := (homogeneousNashEvolution_mem_Icc_on (hflow i) (hK i)
    hρη hη.2 hwindow (X.obj i).basepoint).2
  exact (hj t ht x hx η hη hcut f hf hf0).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal hbudget) _)

/-- Raw original-domain Ricci flow and original basepoint entropy convergence
produce the complete limit, source curvature, noncollapse, positive kernel floor
and strict-preterminal original memory bound. The full original canonical kernel
is selected once before the entropy hypothesis. The same further subsequence
works for every ball/window; only its eventual threshold may depend on them. -/
theorem exists_canonical_preterminal_original_memory_bound
    (hn : 2 ≤ Module.finrank ℝ E)
    (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
    (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
    (hcompact : ∀ j, CompactSpace (X.obj j).M)
    (hconn : ∀ j, ConnectedSpace (X.obj j).M)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (S j).base.metric D.carrier)
    {ρ T : ℝ} (hT : 0 < T) (hρ : ρ < -T)
    (hcarrier : Icc ρ 0 ⊆ D.carrier)
    (hterminal : ∀ j, (S j).base.metric 0 = (X.obj j).metric) :
    letI : ∀ j, CompactSpace (X.obj j).M := hcompact
    letI : ∀ j, ConnectedSpace (X.obj j).M := hconn
    let g := fun j s => (S j).base.metric s
    let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
    Tendsto (fun j => pointedNashEntropy (g j) (K j) ρ 0
      (X.obj j).basepoint) atTop (𝓝 0) →
    ∃ L : ClosedPointedFlowLimit X g T hT,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, 0 ≤ R → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c d r : ℝ, c ≤ d → d < 0 → 0 < r → r ≤ r₀ → -T < c - 5*r^2 →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc c d,
          ∀ x ∈ riemannianClosedBallOf (X.obj (L.subseq (φ j))).metric
            (X.obj (L.subseq (φ j))).basepoint R,
          ∀ η ∈ Ico (-T) 0, η ≤ t - 5*r^2 →
            ENNReal.ofReal (kernelEvolution (g (L.subseq (φ j))) (K (L.subseq (φ j))) η
              (fun y => -pointedNashEntropy (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ η y) t x) ≤
              ENNReal.ofReal A * ENNReal.ofReal
                (-pointedNashEntropy (g (L.subseq (φ j))) (K (L.subseq (φ j))) ρ 0
                  (X.obj (L.subseq (φ j))).basepoint) := by
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  dsimp only
  intro hN
  let g := fun j s => (S j).base.metric s
  let K := fun j => intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  have hρ0 : ρ < 0 := hρ.trans (neg_lt_zero.mpr hT)
  have hS (j : ℕ) : IsSolutionOn (S j) :=
    (hflow j).isSolutionOn_of_ordConnected hinterval hρ0 hcarrier
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (g j) D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (g j) hinterval (hflow j).metric_local_extension
  have hreg : Ioo ρ 0 ⊆ D.regular :=
    (isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  obtain ⟨Cₗ, hclosed⟩ := exists_canonical_closed_pointed_flow_limit.{u, uE} (E := E)
  obtain ⟨_, hlimitProducer⟩ := hclosed ρ (-T) 0 hρ (neg_lt_zero.mpr hT)
  have he := hlimitProducer X S hS hcompact hconn hinterval hregular hflow
    ρ 0 hcarrier le_rfl le_rfl hterminal hN
  have hshift : (fun j v => (S j).base.metric (v + 0)) = g := by
    funext j v
    simp only [g, add_zero]
  have hduration : (0 : ℝ) - -T = T := by simp
  rw [hshift] at he
  have normalize (U : ℝ) (hU : 0 < U) (hUT : U = T)
      (hh : ∃ L : ClosedPointedFlowLimit X g U hU,
        ∀ t ∈ Icc (-U) 0, ∀ x : L.space.M,
          curvDerivNorm 0 (L.flow t) x ≤ Cₗ ρ (-T) 0) :
      ∃ L : ClosedPointedFlowLimit X g T hT,
        ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
          curvDerivNorm 0 (L.flow t) x ≤ Cₗ ρ (-T) 0 := by
    subst U
    exact hh
  obtain ⟨L, hL⟩ := normalize _ _ hduration he
  have hlimit : ∀ s ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow s) x 4 (metricRm04At (L.flow s) x) ≤ (Cₗ ρ (-T) 0)^2 := by
    intro s hs x
    exact (Real.sqrt_le_iff.mp (hL s hs x)).2
  obtain ⟨C, hsource⟩ := exists_canonical_curvature_cylinder_exhaustion.{u, uE} (E := E)
  obtain ⟨hC, hsource⟩ := hsource ρ (-T) 0 hρ (neg_lt_zero.mpr hT)
  have hsource := hsource X S hS hcompact hconn hinterval hregular hflow
    ρ 0 hcarrier le_rfl le_rfl hterminal hN
  have hcurv : ∀ R : ℝ, 0 ≤ R → ∀ᶠ j in atTop, ∀ s ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNorm 0 (g j s) x ≤ C ρ (-T) 0 :=
    fun R hR => (hsource R hR).mono fun j hj s hs x hx => (hj s hs x hx).1
  have hNlower : ∀ᶠ j in atTop,
      -(1 : ℝ) ≤ pointedNashEntropy (g j) (K j) ρ 0 (X.obj j).basepoint := by
    filter_upwards [hN.eventually (lt_mem_nhds (by norm_num : -(1 : ℝ) < 0))] with j hj
    exact hj.le
  have hvol : ∀ R : ℝ, 0 ≤ R → ∃ V r₀ : ℝ, 0 < V ∧ 0 < r₀ ∧
      ∀ᶠ j in atTop, ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        ∀ r : ℝ, 0 < r → r ≤ r₀ → V * r ^ Module.finrank ℝ E ≤
          (riemannianVolumeMeasure 𝓘(ℝ, E) (X.obj j).M (X.obj j).metric).real
            (riemannianBallOf (X.obj j).metric x r) := by
    intro R hR
    let n := Module.finrank ℝ E
    let d := ((n:ℝ)+1)^2 * (C ρ (-T) 0 + 1)
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hunit : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith only [hn0, sq_nonneg (n:ℝ)]
    have hd : 0 < d := by dsimp only [d]; positivity
    have hd1 : 1 ≤ d := by
      dsimp only [d]
      exact one_le_mul_of_one_le_of_one_le hunit (by linarith)
    have hnd : (n:ℝ)^2 * C ρ (-T) 0 ≤ d := by
      calc
        _ ≤ ((n:ℝ)+1)^2 * C ρ (-T) 0 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hn0]) hC.le
        _ ≤ d := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    let r₀ := min (Real.sqrt (-ρ)/2) (min 1 (1/d))
    have hr₀ : 0 < r₀ := lt_min (half_pos (Real.sqrt_pos.mpr (by linarith)))
      (lt_min zero_lt_one (one_div_pos.mpr hd))
    have hrsmall : r₀ ≤ Real.sqrt (-ρ)/2 := min_le_left _ _
    have hr1 : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hrd : r₀ ≤ 1/d := (min_le_right _ _).trans (min_le_right _ _)
    have hrsq : r₀^2 ≤ r₀ := by nlinarith only [hr₀, hr1]
    have hcap : (n:ℝ)^2 * C ρ (-T) 0 * r₀^2 ≤ 1 := calc
      _ ≤ d*r₀^2 := mul_le_mul_of_nonneg_right hnd (sq_nonneg _)
      _ ≤ d*r₀ := mul_le_mul_of_nonneg_left hrsq hd.le
      _ = r₀*d := mul_comm _ _
      _ ≤ 1 := (le_div_iff₀ hd).mp hrd
    let V := RicciFlow.Bamler.Volume.allCenterNoncollapseConstant n 1 R (-ρ)
    refine ⟨V, r₀, RicciFlow.Bamler.Volume.allCenterNoncollapseConstant_pos _ _ _ _, hr₀, ?_⟩
    filter_upwards [hcurv (R+1) (by linarith), hNlower] with j hjcurv hjN
    have hterminalCurv : ∀ y ∈ riemannianBallOf ((S j).family.metric 0)
        (X.obj j).basepoint (R+r₀), curvDerivNorm 0 ((S j).family.metric 0) y ≤ C ρ (-T) 0 := by
      intro y hy
      apply hjcurv 0 ⟨by linarith, le_rfl⟩ y
      change y ∈ riemannianBallOf ((S j).base.metric 0) (X.obj j).basepoint (R+r₀) at hy
      rw [hterminal] at hy
      exact hy.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    intro x hx r hr hrr
    have hxS : x ∈ riemannianClosedBallOf ((S j).family.metric 0) (X.obj j).basepoint R := by
      simpa only [SolutionOn.family_metric, hterminal] using hx
    have hv := RicciFlow.Bamler.Volume.volume_ball_ge_of_basepoint_entropy_and_curvature
      (S j) (hS j) (hK j ρ 0 hρ0 hcarrier)
      (metricFamilyLocallySmoothOn_of_locallySmoothOn (hflow j).metric_local_extension hcarrier)
      hreg hcarrier (show 0 < -ρ by linarith) hR hr₀ hrsmall hC.le hcap
      (by simp) le_rfl (NeZero.pos _) (X.obj j).basepoint
      (by simpa only [g, SolutionOn.family_metric, zero_sub, neg_neg] using hjN)
      hterminalCurv x hxS r hr hrr
    simpa only [V, n, sliceVolume, SolutionOn.family_metric, hterminal] using hv
  obtain ⟨φ, hφ, hbound⟩ := exists_preterminal_original_memory_bound L hn hterminal
    hρ.le hcarrier hflow K hK hC.le hlimit hcurv hvol
  refine ⟨L, φ, hφ, ?_⟩
  intro R hR
  obtain ⟨r₀, hr₀, hbound⟩ := hbound R hR
  refine ⟨r₀, hr₀, ?_⟩
  intro c d r hcd hd hr hrr hbuf
  obtain ⟨A, hA, he⟩ := hbound c d r hcd hd hr hrr hbuf
  refine ⟨A, hA, he.mono ?_⟩
  intro j hj t ht x hx η hη hcut
  exact hj t ht x hx η hη (hρ.trans_le hη.1) hcut

end RicciFlow.Bamler.Regularity
