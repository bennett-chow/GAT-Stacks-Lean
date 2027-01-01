/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.GradientEnergyDifference
import RicciFlow.Analysis.Elliptic.LocalRicciInteriorEnergy
import RicciFlow.Geometry.Operator.LocalAffineJets

/-! Energy stability for actual local constant-Poisson corrections of smooth
inputs.  The equation supplies Laplacian integrability, and the interior buffer
supplies gradient integrability.  A geometric limit is not constructed here. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers DifferentialGeometry.Analysis
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- The actual difference Laplacian is integrable and its conditional average is
bounded by the constant Poisson forcing plus the smooth input's average. -/
theorem poisson_difference_laplacian_integrable_and_average_le
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R : ℝ} (hR : 0 < R) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R)) (c : ℝ)
    (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g h x = c) :
    IntegrableOn (fun x => |laplacian (LeviCivita g) g (fun y => h y - f y) x|)
      (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
      (∫ x, |laplacian (LeviCivita g) g (fun y => h y - f y) x|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
        |c| + ∫ x, |laplacian (LeviCivita g) g f x|
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  let μ := riemannianVolumeMeasure I M g
  let Ω := riemannianBallOf g o R
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsProbabilityMeasure μ[|Ω] := isProbabilityMeasure_cond_riemannianBall g hg o hR
  have hΩ : IsOpen Ω := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hFi : IntegrableOn (laplacian (LeviCivita g) g f) Ω μ :=
    (contMDiff_laplacian_leviCivita g hf).continuous.continuousOn
      |>.integrableOn_compact (hg.closedEBall_isCompact o R)
      |>.mono_set (fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal R from hx).le)
  have hdiff (x : M) (hx : x ∈ Ω) :
      laplacian (LeviCivita g) g (fun y => h y - f y) x =
        c - laplacian (LeviCivita g) g f x := by
    have he := laplacian_affine_two_on g 1 (-1) 0 hΩ hh hf.contMDiffOn hx
    simpa only [one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg, hΔ x hx] using he
  have hconst : IntegrableOn (fun _x : M => c) Ω μ := integrableOn_const hm.2
  have hwi : IntegrableOn (fun x => |laplacian (LeviCivita g) g (fun y => h y - f y) x|) Ω μ := by
    apply (hconst.sub hFi).abs.congr
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp only [Pi.sub_apply, hdiff x hx]
  have hFic : Integrable (fun x => |laplacian (LeviCivita g) g f x|) μ[|Ω] :=
    hFi.abs.smul_measure (ENNReal.inv_ne_top.mpr hm.1)
  have hwic : Integrable (fun x => |laplacian (LeviCivita g) g (fun y => h y - f y) x|) μ[|Ω] :=
    hwi.smul_measure (ENNReal.inv_ne_top.mpr hm.1)
  refine ⟨hwi, ?_⟩
  have hb := integral_mono_ae hwic ((integrable_const |c|).add hFic)
    (ProbabilityTheory.ae_cond_of_forall_mem hΩ.measurableSet (fun x hx => by
      change |laplacian (LeviCivita g) g (fun y => h y - f y) x| ≤
        |c| + |laplacian (LeviCivita g) g f x|
      rw [hdiff x hx]
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le c 0 (laplacian (LeviCivita g) g f x)))
  simp only [Pi.add_apply] at hb
  rw [integral_add (integrable_const |c|) hFic, integral_const, probReal_univ, one_smul] at hb
  exact hb

/-- The constant Poisson equation derives the forcing integrability needed by
local Caccioppoli; the comparison potential remains the given smooth function. -/
theorem poisson_difference_halfBall_energy_le_of_abs_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {δ R ε : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o R)) (c : ℝ)
    (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g h x = c)
    (hε : ∀ x ∈ riemannianBallOf g o R, |h x - f x| ≤ ε) :
    (∫ x in riemannianBallOf g o (R / 2), normGradSqFun g (fun y => h y - f y) x
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) ≤
      2 * ε * (|c| + ∫ x, |laplacian (LeviCivita g) g f x|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) +
      16 * ricciCutoffBound (Module.finrank ℝ E) * ε ^ 2 / R ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hLi, hL⟩ := poisson_difference_laplacian_integrable_and_average_le g hg o hR hf hh c hΔ
  have hb := normGradSq_halfBall_integral_cond_le_of_contMDiffOn
    g hg hn o hδ hR hscale hRic (hh.sub hf.contMDiffOn) hLi hε
  have ho : o ∈ riemannianBallOf g o R := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hε0 : 0 ≤ ε := (abs_nonneg (h o - f o)).trans (hε o ho)
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε0)) le_rfl)

/-- For local constant-Poisson solutions compared with smooth inputs, uniform
scalar convergence and bounded input Laplacian averages force the actual interior
gradient error to vanish.  The equation supplies forcing integrability. -/
theorem tendsto_poisson_difference_halfBall_energy_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (c : ℝ) (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = c)
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |h i x - f i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (f i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (fun y => h i y - f i y) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hD
  have hdata (i : ι) := poisson_difference_laplacian_integrable_and_average_le
    (g i) (hg i) (o i) hR (hf i) (hh i) c (hΔ i)
  apply tendsto_normGradSq_halfBall_integral_cond_zero_of_contMDiffOn N g hg hn o
    hδ hR hscale hRic (fun i y => h i y - f i y)
    (fun i => (hh i).sub (hf i).contMDiffOn) hε hεlim (D := |c| + D)
    (fun i => (hdata i).1)
  intro i
  exact (hdata i).2.trans (add_le_add le_rfl (hD i))

/-- A local constant-Poisson correction has the same limiting interior energy as
its smooth input once the actual scalar error vanishes and input Laplacian averages
stay bounded.  Both gradient integrability statements are derived on the buffer. -/
theorem tendsto_poisson_halfBall_energy_of_input_energy
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, T2Space (TangentBundle I (N i))] [∀ i, SigmaCompactSpace (N i)]
    [∀ i, ConnectedSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hn : 2 ≤ Module.finrank ℝ E)
    (o : ∀ i, N i) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hscale : δ * R ≤ 1)
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (f h : ∀ i, N i → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) R))
    (c : ℝ) (hΔ : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R →
      laplacian (LeviCivita (g i)) (g i) (h i) x = c)
    {ε : ι → ℝ} (hε : ∀ i x, x ∈ riemannianBallOf (g i) (o i) R → |h i x - f i x| ≤ ε i)
    {l : Filter ι} (hεlim : Tendsto ε l (𝓝 0)) {D a : ℝ} :
    let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
    let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
    (∀ i, (∫ x, |laplacian (LeviCivita (g i)) (g i) (f i) x|
      ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ D) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (f i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 a) →
    Tendsto (fun i => ∫ x in riemannianBallOf (g i) (o i) (R / 2),
      normGradSqFun (g i) (h i) x
        ∂(riemannianVolumeMeasure I (N i) (g i))[|riemannianBallOf (g i) (o i) R]) l (𝓝 a) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (N i) := fun i => borel (N i)
  let : ∀ i, BorelSpace (N i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hD hknown
  let μ (i : ι) := riemannianVolumeMeasure I (N i) (g i)
  let Ω (i : ι) := riemannianBallOf (g i) (o i) R
  let B (i : ι) := riemannianBallOf (g i) (o i) (R / 2)
  have hΩ (i : ι) : IsOpen (Ω i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hB (i : ι) : IsOpen (B i) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hsub (i : ι) : B i ⊆ Ω i := riemannianBallOf_mono (g i) (o i) (by linarith)
  have hlocalInt (i : ι) {v : N i → ℝ}
      (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (Ω i)) :
      IntegrableOn (normGradSqFun (g i) v) (B i) (μ i)[|Ω i] := by
    let : IsLocallyFiniteMeasure (μ i) := riemannianVolumeMeasure_isLocallyFiniteMeasure (g i)
    have hclosed : riemannianClosedBallOf (g i) (o i) (R / 2) ⊆ Ω i := by
      intro x hx
      exact (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal (R / 2) from hx).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
    have hi : IntegrableOn (normGradSqFun (g i) v) (B i) (μ i) :=
      ((contMDiffOn_inner_gradFun (g i) (hΩ i) hv hv).continuousOn.mono hclosed)
        |>.integrableOn_compact ((hg i).closedEBall_isCompact (o i) (R / 2))
        |>.mono_set (fun _ hx =>
          (show riemannianEDistOf (g i) (o i) _ < ENNReal.ofReal (R / 2) from hx).le)
    have hm := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
    change Integrable (normGradSqFun (g i) v) (((μ i)[|Ω i]).restrict (B i))
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict_of_subset (hsub i)]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr hm.1)
  have herror := tendsto_poisson_difference_halfBall_energy_zero N g hg hn o
    hδ hR hscale hRic f h hf hh c hΔ hε hεlim hD
  exact RicciFlow.Analysis.Estimates.tendsto_normGradSq_integral_of_difference_energy_zero
    N g (fun i => (μ i)[|Ω i]) B hB h f (fun i => (hh i).mono (hsub i))
    (fun i => (hf i).contMDiffOn) (fun i => hlocalInt i (hh i))
    (fun i => hlocalInt i (hf i).contMDiffOn) hknown herror

end RicciFlow.Analysis.Elliptic
