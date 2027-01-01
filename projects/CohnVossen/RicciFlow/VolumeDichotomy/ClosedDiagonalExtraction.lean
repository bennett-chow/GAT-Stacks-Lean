/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferTransport
import RicciFlow.VolumeDichotomy.KernelEmbeddedDensity
import RicciFlow.VolumeDichotomy.ClosedDiagonalCutoff
import Mathlib.Probability.Kernel.Defs
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # One based kernel diagonal after geometric buffering

The approximations and their local density convergence are explicit producer
inputs. The theorem chooses actual members of those sequences at the common
pole time, after the compact buffer and all compact tests have been fixed.
It derives transferred mass and second moments, rather than assuming them.
The raw coordinate identities retain the original Riemannian reference volume.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure ProbabilityTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- A row of the actual probability kernel, with its pole and slice time
visible. The same pole time is used before and after the inner selection. -/
def poleKernelMeasure {X : Type*} [MeasurableSpace X]
    (κ : Kernel ((ℝ × X) × ℝ) X) (h : ℝ) (p : X) (s : ℝ) : Measure X := κ ((h,p),s)

instance poleKernelMeasure_probability {X : Type*} [MeasurableSpace X]
    (κ : Kernel ((ℝ × X) × ℝ) X) [IsMarkovKernel κ] (h : ℝ) (p : X) (s : ℝ) :
    IsProbabilityMeasure (poleKernelMeasure κ h p s) := by
  dsimp [poleKernelMeasure]
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [NeZero (Module.finrank ℝ E)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A conditional extraction from actual based kernel sequences. The producer
must supply the inner approximations, smooth local density convergence and
coordinate measure identities. All buffers and all retained kernel estimates
in the conclusion are then constructed at one inner index per outer model.
The finite geometric requirements can record domain, metric-jet and equation
errors from the same smooth approximations. No splitting or limit is assumed. -/
theorem exists_time_uniform_pole_kernel_diagonal
    (g : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gbar : ℕ → ℕ → ℝ → SmoothRiemannianMetric J N) (a b : ℕ → ℝ) (h : ℝ)
    (p : ℕ → M) (R ε : ℕ → ℝ) (V : ℝ → ℝ) (hR : ∀ i, 0 < R i) (hε : ∀ i, 0 < ε i)
    (κ : ℕ → Kernel ((ℝ × M) × ℝ) M) [∀ i, IsMarkovKernel (κ i)]
    (κbar : ℕ → ℕ → Kernel ((ℝ × N) × ℝ) N) [∀ i j, IsMarkovKernel (κbar i j)]
    (Φ : ℕ → ℕ → PartialDiffeomorph I J M N ∞)
    (hg : ∀ i, tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc (a i) (b i))
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g i t) x))
    (hcomplete : ∀ i t, t ∈ Icc (a i) (b i) → RiemannianMetricComplete (I := I) (g i t))
    (exhaustion : ℕ → Set M) (hcompact : ∀ n, IsCompact (exhaustion n))
    (hmono : Monotone exhaustion) (hexhaust : ⋃ n, exhaustion n = univ)
    (hcontinuousMass : ∀ i n, ContinuousOn
      (fun s => (poleKernelMeasure (κ i) h (p i) s).real (exhaustion n)) (Icc (a i) (b i)))
    (u : ℕ → ℝ → M → ℝ)
    (hu : ∀ i, ContinuousOn (Function.uncurry (u i)) (Icc (a i) (b i) ×ˢ univ))
    (hu2 : ∀ i s, s ∈ Icc (a i) (b i) →
      Integrable (fun x => (u i s x) ^ 2) (poleKernelMeasure (κ i) h (p i) s))
    (hV : ∀ i s, s ∈ Icc (a i) (b i) →
      (∫ x, (u i s x) ^ 2 ∂poleKernelMeasure (κ i) h (p i) s) ≤ V s)
    (ρ : ℕ → ℝ → M → ℝ≥0) (ρbar : ℕ → ℕ → ℝ → M → ℝ≥0)
    (hρ : ∀ i s, s ∈ Icc (a i) (b i) → Continuous (ρ i s))
    (hρbar : ∀ i j s, s ∈ Icc (a i) (b i) → Continuous (ρbar i j s))
    (hdensity : ∀ i s, s ∈ Icc (a i) (b i) → poleKernelMeasure (κ i) h (p i) s =
      (riemannianVolumeMeasure I M (g i 0)).withDensity (fun x => (ρ i s x : ℝ≥0∞)))
    (hlocal : ∀ i (C : Set M), IsCompact C → ∀ᶠ j in atTop,
      C ⊆ (Φ i j).source ∧ ∀ s ∈ Icc (a i) (b i),
        (poleKernelMeasure (κbar i j) h (Φ i j (p i)) s).real ((Φ i j) '' C) =
          ∫ x in C, (ρbar i j s x : ℝ) ∂riemannianVolumeMeasure I M (g i 0) ∧
        (∫ y in (Φ i j) '' C, (u i s ((Φ i j).symm y)) ^ 2
            ∂poleKernelMeasure (κbar i j) h (Φ i j (p i)) s) =
          ∫ x in C, (u i s x) ^ 2 * (ρbar i j s x : ℝ)
            ∂riemannianVolumeMeasure I M (g i 0))
    (hconverge : ∀ i (C : Set M), IsCompact C → ∀ δ > 0, ∀ᶠ j in atTop,
      ∀ s ∈ Icc (a i) (b i), ∀ x ∈ C, |(ρbar i j s x : ℝ) - ρ i s x| ≤ δ)
    (hmetric : ∀ i (C : Set M), IsCompact C → ∀ᶠ j in atTop,
      ∀ s ∈ Icc (a i) (b i), ∀ x ∈ C, ∀ v : TangentSpace I x,
        (g i s).inner x v v ≤ 4 * (gbar i j s).inner (Φ i j x)
          (mfderiv I J (Φ i j) x v) (mfderiv I J (Φ i j) x v))
    (geometric : ℕ → Set M → ℕ → ℕ → Prop)
    (hgeom : ∀ i C, IsCompact C → ∀ k, ∀ᶠ j in atTop, geometric i C k j)
    (lower : ℕ → ℕ) :
    ∃ (K U : ℕ → Set M) (inner : ℕ → ℕ), ∀ i,
      IsCompact (K i) ∧ IsOpen (U i) ∧ IsCompact (closure (U i)) ∧ K i ⊆ U i ∧ p i ∈ U i ∧
      (∀ s ∈ Icc (a i) (b i), (poleKernelMeasure (κ i) h (p i) s).real (K i)ᶜ < ε i) ∧
      (∀ s ∈ Icc (a i) (b i), ∀ x ∈ K i, ∀ y ∉ U i,
        ENNReal.ofReal (3 * R i) < riemannianEDistOf (I := I) (g i s) x y) ∧
      lower i ≤ inner i ∧ closure (U i) ⊆ (Φ i (inner i)).source ∧
      (∀ s ∈ Icc (a i) (b i),
        (poleKernelMeasure (κbar i (inner i)) h (Φ i (inner i) (p i)) s).real
          ((Φ i (inner i)) '' K i)ᶜ < 2 * ε i) ∧
      (∀ s ∈ Icc (a i) (b i),
        (∫ y in (Φ i (inner i)) '' closure (U i), (u i s ((Φ i (inner i)).symm y)) ^ 2
          ∂poleKernelMeasure (κbar i (inner i)) h (Φ i (inner i) (p i)) s) ≤ 1 + V s) ∧
      (∀ s ∈ Icc (a i) (b i), ∀ x ∈ K i,
        riemannianClosedBallOf (gbar i (inner i) s) (Φ i (inner i) x) (R i) ⊆
          (Φ i (inner i) : M → N) '' U i) ∧
      ∀ k ≤ i, geometric i (closure (U i)) k (inner i) := by
  classical
  let m i := riemannianVolumeMeasure I M (g i 0)
  have (i : ℕ) : IsLocallyFiniteMeasure (m i) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (g i 0)
  have hbuffer (i : ℕ) : ∃ K U : Set M,
      IsCompact K ∧ IsOpen U ∧ IsCompact (closure U) ∧ K ⊆ U ∧ p i ∈ U ∧
      (∀ s ∈ Icc (a i) (b i), (poleKernelMeasure (κ i) h (p i) s).real Kᶜ < ε i) ∧
      ∀ s ∈ Icc (a i) (b i), ∀ x ∈ K, ∀ y ∉ U,
        ENNReal.ofReal (3 * R i) < riemannianEDistOf (I := I) (g i s) x y := by
    obtain ⟨n, hmass⟩ := compact_exhaustion_captures_kernel_mass_uniformly
      (fun s => poleKernelMeasure (κ i) h (p i) s) exhaustion hcompact hmono hexhaust
      isCompact_Icc (hcontinuousMass i) (hε i)
    obtain ⟨U, hU, hcU, hKU, hb⟩ := exists_time_uniform_riemannian_buffer (g i) (a i) (b i)
      (hg i) (hcomplete i) (exhaustion n ∪ {p i}) ((hcompact n).union isCompact_singleton)
      (p i) (R := 3 * R i) (mul_nonneg (by norm_num) (hR i).le)
    exact ⟨exhaustion n, U, hcompact n, hU, hcU, fun x hx => hKU (Or.inl hx),
      hKU (Or.inr rfl), hmass, fun s hs x hx => hb s hs x (Or.inl hx)⟩
  choose K U hK hU hcU hKU hpU hmass hbuffer using hbuffer
  have hus (i s) (hs : s ∈ Icc (a i) (b i)) : Continuous (u i s) :=
    continuousOn_univ.mp (ContinuousOn.uncurry_left s hs (hu i))
  have hmoment (i : ℕ) : ∀ᶠ j in atTop, ∀ s ∈ Icc (a i) (b i),
      |(∫ x in closure (U i), (u i s x) ^ 2 * (ρbar i j s x : ℝ) ∂m i) -
        ∫ x in closure (U i), (u i s x) ^ 2 * (ρ i s x : ℝ) ∂m i| < 1 := by
    have hcs : ContinuousOn (fun z : ℝ × M => (u i z.1 z.2) ^ 2)
        (Icc (a i) (b i) ×ˢ closure (U i)) :=
      ((hu i).pow 2).mono (prod_mono Subset.rfl (subset_univ _))
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod (hcU i)).image_of_continuousOn hcs.abs).bddAbove
    apply compact_kernel_integrals_converge_uniformly (m i) (hcU i).measure_lt_top
      (Icc (a i) (b i)) (fun s x => (u i s x) ^ 2) (fun s x => (ρ i s x : ℝ))
      (fun j s x => (ρbar i j s x : ℝ))
    · intro s hs
      exact (((hus i s hs).pow 2).mul
        (continuous_subtype_val.comp (hρ i s hs))).continuousOn.integrableOn_compact (hcU i)
    · intro j s hs
      exact (((hus i s hs).pow 2).mul
        (continuous_subtype_val.comp (hρbar i j s hs))).continuousOn.integrableOn_compact (hcU i)
    · exact le_max_right C 0
    · intro s hs x hx
      exact (hC ⟨(s,x), ⟨hs,hx⟩, rfl⟩).trans (le_max_left C 0)
    · exact hconverge i (closure (U i)) (hcU i)
    · norm_num
  have hmassconv (i : ℕ) : ∀ᶠ j in atTop, ∀ s ∈ Icc (a i) (b i),
      |(∫ x in K i, (ρbar i j s x : ℝ) ∂m i) - ∫ x in K i, (ρ i s x : ℝ) ∂m i| < ε i := by
    simpa only [one_mul] using
      compact_kernel_integrals_converge_uniformly (m i) (hK i).measure_lt_top
      (Icc (a i) (b i)) (fun _ _ => 1) (fun s x => (ρ i s x : ℝ))
      (fun j s x => (ρbar i j s x : ℝ))
      (fun s hs => (continuous_const.mul
        (continuous_subtype_val.comp (hρ i s hs))).continuousOn.integrableOn_compact (hK i))
      (fun j s hs => (continuous_const.mul
        (continuous_subtype_val.comp (hρbar i j s hs))).continuousOn.integrableOn_compact (hK i))
      (C := 1) zero_le_one (fun _ _ _ _ => by norm_num)
      (hconverge i (K i) (hK i)) (ε i) (hε i)
  let P : ℕ → ℕ → ℕ → Prop := fun i k j =>
      (geometric i (closure (U i)) k j ∧
        ∀ s ∈ Icc (a i) (b i), ∀ x ∈ closure (U i), ∀ v : TangentSpace I x,
          (g i s).inner x v v ≤ 4 * (gbar i j s).inner (Φ i j x)
            (mfderiv I J (Φ i j) x v) (mfderiv I J (Φ i j) x v)) ∧
      (closure (U i) ⊆ (Φ i j).source ∧
        (∀ s ∈ Icc (a i) (b i),
          (poleKernelMeasure (κbar i j) h (Φ i j (p i)) s).real ((Φ i j) '' K i)ᶜ < 2 * ε i) ∧
        ∀ s ∈ Icc (a i) (b i),
          (∫ y in (Φ i j) '' closure (U i), (u i s ((Φ i j).symm y)) ^ 2
            ∂poleKernelMeasure (κbar i j) h (Φ i j (p i)) s) ≤ 1 + V s)
  have hall : ∀ i k, ∀ᶠ j in atTop, P i k j := by
    intro i k
    filter_upwards [hgeom i (closure (U i)) (hcU i) k, hlocal i (K i) (hK i),
      hlocal i (closure (U i)) (hcU i), hmassconv i, hmoment i,
      hmetric i (closure (U i)) (hcU i)] with j hg hjK hjU hjmass hjmoment hjmetric
    refine ⟨⟨hg, hjmetric⟩, hjU.1, ?_, ?_⟩
    · intro s hs
      have hmeas : MeasurableSet ((Φ i j) '' K i) :=
        ((hK i).image_of_continuousOn
          ((Φ i j).contMDiffOn_toFun.continuousOn.mono hjK.1)).measurableSet
      rw [measureReal_compl hmeas, probReal_univ, (hjK.2 s hs).1]
      have hsource : (poleKernelMeasure (κ i) h (p i) s).real (K i) =
          ∫ x in K i, (ρ i s x : ℝ) ∂m i := by
        have he := kernel_setIntegral_withDensity (m i) (ρ i s) (hρ i s hs).measurable
          (fun _ => 1) (hK i).measurableSet
        rw [← hdensity i s hs] at he
        simpa only [setIntegral_const, smul_eq_mul, mul_one, one_mul] using he
      have htail := hmass i s hs
      rw [measureReal_compl (hK i).measurableSet, probReal_univ, hsource] at htail
      linarith [neg_abs_le ((∫ x in K i, (ρbar i j s x : ℝ) ∂m i) -
        ∫ x in K i, (ρ i s x : ℝ) ∂m i), hjmass s hs]
    · intro s hs
      rw [(hjU.2 s hs).2]
      have hsource : (∫ x in closure (U i), (u i s x) ^ 2 * (ρ i s x : ℝ) ∂m i) ≤ V s := by
        rw [← kernel_setIntegral_withDensity (m i) (ρ i s) (hρ i s hs).measurable
          (fun x => (u i s x) ^ 2) (hcU i).measurableSet, ← hdensity i s hs]
        exact (setIntegral_le_integral (hu2 i s hs)
          (Eventually.of_forall (fun x => sq_nonneg _))).trans (hV i s hs)
      linarith [le_abs_self ((∫ x in closure (U i), (u i s x) ^ 2 * (ρbar i j s x : ℝ) ∂m i) -
        ∫ x in closure (U i), (u i s x) ^ 2 * (ρ i s x : ℝ) ∂m i), hjmoment s hs]
  obtain ⟨inner, hlower, hinner⟩ := exists_single_inner_diagonal P hall lower
  refine ⟨K, U, inner, ?_⟩
  intro i
  have hgood := (hinner i 0 (Nat.zero_le i)).2
  refine ⟨hK i, hU i, hcU i, hKU i, hpU i, hmass i, hbuffer i, hlower i,
    hgood.1, hgood.2.1, hgood.2.2, ?_, fun k hk => (hinner i k hk).1.1⟩
  intro s hs x hx
  exact approximation_ball_captured_by_kernel_buffer (g i s) (gbar i (inner i) s)
    (Φ i (inner i)) (hcomplete i s hs) (hR i)
    (subset_closure.trans hgood.1) (hbuffer i s hs)
    (fun y hy v => (hinner i 0 (Nat.zero_le i)).1.2 s hs y (subset_closure hy) v) hx

end RicciFlow.VolumeDichotomy
