/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceKernelMassBound
import RicciFlow.VolumeDichotomy.ClosedRegularityKernels
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationCanonical
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationConsumer
import RicciFlow.VolumeDichotomy.ConjugateMinimalMetricUnit
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassOriginal
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison

/-! # Positive-source Duhamel comparison from local viscosity theory on the canonical flow -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All nonnegative continuous sources and all supersolutions in the frozen
contract are covered. Spatial and temporal truncations do not change the
initial term, the source integral or their three integrability conclusions. -/
theorem positiveSourceDuhamelComparison_of_ishii_and_minimal_markov
    (hdim : Module.finrank ℝ E = 4) (κ : M → Kernel ℝ M) [∀ p, IsMarkovKernel (κ p)]
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t))
    (hIshii : IshiiHeatSupersolutionStatement (E := E) (M := M)) :
    PositiveSourceDuhamelComparisonStatement hn (fun p t => κ p t) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  obtain ⟨χ,D,hχ,hD,hunit,hone,hzero,hres⟩ := exists_positiveSourceSaturation_canonical_cutoffs
    hn hdim
  let ζ := fun R => regularitySpatialCutoff hn 1 χ R
  let G := localSignScaledMetric hn 1 zero_lt_one
  intro p s hs U Q hU hQ hsp hU0 hQ0 hpde
  have hband : Icc s 0 ⊆ Iio (1 : ℝ) := fun t ht => ht.2.trans_lt zero_lt_one
  have hζs (R : ℝ) := regularitySpatialCutoff_joint_smooth hn zero_lt_one hχ R
  have hζc (R : ℝ) : ContinuousOn (uncurry (ζ R)) (Icc s 0 ×ˢ univ) :=
    (hζs R).continuousOn.mono (prod_mono hband subset_rfl)
  apply positiveSourceSaturation_comparison_on_band (κ p) p hs hD.le U Q ζ hU hQ hU0 hQ0
    hζc (fun t _ x => positiveSourceSaturation_canonical_cutoff_tendsto_one hn hone 1 t x)
  intro R L hR hL
  let V := fun t x => (ζ R t x)^2*positiveSourceSaturation L (U t x)
  let A := fun t x => (ζ R t x)^2*(positiveSourceSaturationSlope L (U t x)*Q t x)
  let C := 8*L*D/R
  let l := s-1
  have hls : l < s := by dsimp [l]; linarith
  obtain ⟨k,H⟩ := hmin 1 l 0 zero_lt_one (hls.trans hs) zero_lt_one p
  have he : transportedPoleMeasure hn (fun p t => κ p t) 1 0 p = fun t => κ p t := by
    funext t; rw [transportedPoleMeasure_zero,div_one]
  rw [he] at H
  have hcV : ContinuousOn (uncurry V) (Icc s 0 ×ˢ univ) :=
    ((hζc R).pow 2).mul ((positiveSourceSaturation_contDiff L).continuous.comp_continuousOn hU)
  have hcA : ContinuousOn (uncurry A) (Icc s 0 ×ˢ univ) := ((hζc R).pow 2).mul
    (((positiveSourceSaturationSlope_continuous L).comp_continuousOn hU).mul hQ)
  have hs0 : s ∈ Icc s 0 := ⟨le_rfl,hs.le⟩
  have h00 : (0 : ℝ) ∈ Icc s 0 := ⟨hs.le,le_rfl⟩
  have hζ1 (t : ℝ) (x : M) : ζ R t x ∈ Icc 0 1 := hunit _
  obtain ⟨K,hK,hKζ⟩ := regularitySpatialCutoff_uniform_support hn zero_lt_one
    (b := 0) zero_lt_one hR hzero
  have hz (t : ℝ) (ht : t ∈ Icc s 0) (x : M) (hx : x ∉ K) : ζ R t x = 0 := by
    by_contra h; exact hx (hKζ t ht.2 h)
  have htζ (t : ℝ) (ht : t ∈ Ioo s 0) (x : M) : DifferentiableAt ℝ (fun τ => ζ R τ x) t := by
    have ht1 := ht.2.trans zero_lt_one
    have hc := (hζs R).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (s := Iio (1 : ℝ)) (fun t ht => ⟨ht,mem_univ x⟩)
    exact (hc.contDiffOn.contDiffAt (isOpen_Iio.mem_nhds ht1)).differentiableAt (by simp)
  have hsζ (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ζ R t) :=
    hχ.contMDiff.comp ((scalarCanonicalPotential_smooth hn (t/1)).div_const R)
  have htU (t : ℝ) (ht : t ∈ Ioo s 0) (x : M) :
      DifferentiableAt ℝ (fun τ => U τ x) t ∧
        Q t x ≤ deriv (fun τ => U τ x) t - laplacian (LeviCivita (G t)) (G t) (U t) x := by
    obtain ⟨d,hd,hle⟩ := hpde t (Ioo_subset_Icc_self ht) x
    have h := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ⟨h.differentiableAt,by
      rw [h.deriv,show G t = scalarCanonicalMetric hn t from localSignScaledMetric_unit_eq hn t]
      linarith⟩
  have hcompact := H.compact_forced_lintegral hls hs ((localSignScaledMetric_isRicciFlowOn hn
    zero_lt_one).mono hband)
    hIshii (fun _ _ => inferInstance) (V := V) (A := A) (C := C) (by dsimp [C]; positivity)
    hcV hcA (fun x => mul_nonneg (sq_nonneg _) (positiveSourceSaturation_mem_Icc hL (hU0 s hs0
      x)).1)
    (fun t ht x => mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (hQ0 t ht x)))
    (fun t ht => ((hsζ t).pow 2).mul ((positiveSourceSaturation_contDiff L).contMDiff.comp
      (hsp t (Ioo_subset_Icc_self ht))))
    (fun t ht x => ((htζ t ht x).pow 2).mul
      ((positiveSourceSaturation_hasDerivAt hL _).differentiableAt.comp t (htU t ht x).1))
    (fun t ht x => by
      have h := hres 1 R t zero_lt_one hR (ht.2.trans zero_lt_one) U x L (Q t x) hL
        (hsp t (Ioo_subset_Icc_self ht)) (htU t ht x).1 (hU0 t (Ioo_subset_Icc_self ht) x) (htU
          t ht x).2
      simpa only [A,V,C,ζ,G,one_mul,mul_assoc] using h)
    hK (fun t ht x hx => by simp [V,hz t ht x hx]) (fun t ht x hx => by simp [A,hz t ht x hx])
  apply hcompact.trans (ENNReal.ofReal_le_ofReal ?_)
  have hterm : V 0 p ≤ U 0 p := by
    dsimp only [V]
    apply positiveSourceSaturation_square_cutoff_le_input hL (hU0 0 h00 p)
    rw [abs_of_nonneg (hζ1 0 p).1]
    exact (hζ1 0 p).2
  dsimp only [C]
  rw [abs_of_neg hs]
  linarith only [hterm,show 8*L*D/R*(0-s) = 8*L*D*(-s)/R by ring]

/-- For the given classical model every originally chosen strict-past row
is retained. Its probability follows from the checked compactness and cutoff
arguments. The only local PDE input here is Ishii's distribution theorem. -/
theorem CandidateCanonicalLimitWitness.positiveSourceDuhamelComparison_of_ishii
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t))
    (hIshii : IshiiHeatSupersolutionStatement (E := E) (M := M)) :
    PositiveSourceDuhamelComparisonStatement hn (fun p t => κ p t) := by
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have H := positiveSourceDuhamelComparison_of_ishii_and_minimal_markov W.source.dimension κ'
    (hmin.pastDiracKernel κ) hIshii
  exact H.congr_past fun x _ ht => pastDiracKernel_apply_of_neg (κ x) x ht

end RicciFlow.VolumeDichotomy
