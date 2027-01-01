/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CenterBallMass
import RicciFlow.Bamler.Transport.NeighborhoodSlices
import RicciFlow.Bamler.Kernel.ForwardSetMass
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Transport-slice volume from a common source ball

One actual center and its first-moment transport estimate put at least half
of each slice pole's probability in a fixed source ball. Integration in the
actual later volume and the actual Ricci waiting-time scalar bound control
the slice volume. The initial Dirac face is included.

This is an actual-Ricci dependency for Bamler I, arXiv:2008.07093v3,
`Thm_parab_time_slice_vol`. The source's super-Ricci scope is a separate
discrepancy; the entropy-normalized source conclusion is a later assembly.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

omit [PreconnectedSpace M] in
private theorem integrable_set_probability
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    Integrable (fun x => (conjugateKernelMeasure g K t x s).real Ω) (sliceVolume g t) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simp_rw [conjugateKernelMeasure_self, Measure.dirac_real_apply]
    exact (integrable_const (1 : ℝ)).indicator hΩ
  · exact (conjugateKernelMeasure_real_contMDiff hK has hlt htb hΩ).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A genuine waiting interval bounds every transport slice by one source
ball about an actual center. Its radius has an arbitrary positive margin.
No scalar or forward-mass estimate is assumed, and all slice times are
allowed, including the initial Dirac face and empty time slices. -/
theorem volume_transportNeighborhood_slice_le_source_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p : SlabPoint M a b) {A Tminus Tplus ρ δ : ℝ}
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hpast : a ≤ p.2.1 - Tminus - δ) (hn : 0 < Module.finrank ℝ E)
    {z : M} (hz : IsHnCenter S.family.metric K p.1 p.2.1 (p.2.1 - Tminus) z)
    (t : Icc a b) :
    (sliceVolume S.family.metric t.1).real
        {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p A Tminus Tplus} ≤
      2 * Real.exp ((Module.finrank ℝ E : ℝ) * (Tminus + Tplus) / (2 * δ)) *
        (sliceVolume S.family.metric (p.2.1 - Tminus)).real
          (riemannianBallOf (S.family.metric (p.2.1 - Tminus)) z
            (2 * (ρ + A + Real.sqrt (Hn (Module.finrank ℝ E) * Tminus)))) := by
  classical
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨z⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let s := p.2.1 - Tminus
  let n : ℝ := Module.finrank ℝ E
  let R := 2 * (ρ + A + Real.sqrt (Hn (Module.finrank ℝ E) * Tminus))
  let Ω := riemannianBallOf (S.family.metric s) z R
  let U := {y : M | (y, t) ∈ transportNeighborhood S.family.metric K hK p A Tminus Tplus}
  have hU : MeasurableSet U :=
    (isOpen_transportNeighborhood_slice hK p A Tminus Tplus t).measurableSet
  have hΩ : MeasurableSet Ω :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (S.family.metric s) z) continuous_const).measurableSet
  have hRpos : 0 < R := by
    dsimp only [R]
    positivity
  have has : a ≤ s := hpast.trans (sub_le_self s hδ.le)
  have hsb : s ≤ b := hz.1.trans p.2.2.2
  have hempty (he : U = ∅) : (sliceVolume S.family.metric t.1).real U ≤
      2 * Real.exp (n * (Tminus + Tplus) / (2 * δ)) *
        (sliceVolume S.family.metric s).real Ω := by
    rw [he, measureReal_empty]
    positivity
  by_cases hst : s ≤ t.1
  · by_cases ht : t.1 ≤ p.2.1 + Tplus
    · have hscalar (y : M) : -n / (2 * δ) ≤ metricScalarAt (S.family.metric s) y := by
        have hh := scalar_lower_bound_from_earlier_slice S hS (sub_lt_self s hδ)
          (fun q hq => hcarrier ⟨hpast.trans hq.1, hq.2.trans hsb⟩)
          (fun q hq => hflow ⟨hpast.trans_lt hq.1, hq.2.trans_le hsb⟩) y
        rw [sub_sub_cancel] at hh
        exact hh.le
      let f := fun y => (conjugateKernelMeasure S.family.metric K t.1 y s).real Ω
      have hfi : Integrable f (sliceVolume S.family.metric t.1) :=
        integrable_set_probability hK has hst t.2.2 hΩ
      have hhalf (y : M) (hy : y ∈ U) : 1 / 2 ≤ f y := by
        obtain ⟨_, _, _, _, hdist⟩ := hy
        have hm := one_sub_div_le_ball_of_isHnCenter hK p (y, t) has hz.1 hst hz hRpos
        simp only [show p.2.1 - s = Tminus by dsimp only [s]; ring] at hm
        have hd : (Real.sqrt (Hn (Module.finrank ℝ E) * Tminus) +
            distanceAt S.family.metric K hK p (y, t) has hz.1 hst) / R ≤ 1 / 2 :=
          (div_le_iff₀ hRpos).mpr (by dsimp only [R]; linarith only [hdist, hρ])
        change 1 / 2 ≤ (conjugateKernelMeasure S.family.metric K t.1 y s).real Ω
        linarith only [hm, hd]
      have hind : Integrable (U.indicator (fun _ : M => (1 / 2 : ℝ)))
          (sliceVolume S.family.metric t.1) := (integrable_const _).indicator hU
      have hint : (sliceVolume S.family.metric t.1).real U * (1 / 2) ≤
          ∫ y, f y ∂sliceVolume S.family.metric t.1 := by
        have hh := integral_mono hind hfi (fun y => by
          by_cases hy : y ∈ U
          · rw [indicator_of_mem hy]
            exact hhalf y hy
          · rw [indicator_of_notMem hy]
            exact measureReal_nonneg)
        simpa only [integral_indicator hU, setIntegral_const, smul_eq_mul] using hh
      have hmass := conjugateKernel_set_mass_le_exp_of_initial_scalar_lower
        S hS hK hg hflow hcarrier has hst t.2.2 hscalar hΩ
      have hexp : Real.exp (-(-n / (2 * δ)) * (t.1 - s)) ≤
          Real.exp (n * (Tminus + Tplus) / (2 * δ)) := by
        apply Real.exp_le_exp.mpr
        have hgap : t.1 - s ≤ Tminus + Tplus := by dsimp only [s]; linarith only [ht]
        have hc : 0 ≤ n / (2 * δ) :=
          div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hδ.le)
        have hh := mul_le_mul_of_nonneg_left hgap hc
        convert hh using 1 <;> ring
      have htotal := hmass.trans (mul_le_mul_of_nonneg_right hexp measureReal_nonneg)
      change (sliceVolume S.family.metric t.1).real U ≤ _
      change (∫ y, f y ∂sliceVolume S.family.metric t.1) ≤ _ at htotal
      linarith only [hint, htotal]
    · apply hempty
      ext y
      exact iff_false_intro (fun ⟨_, _, _, h, _⟩ => ht h)
  · apply hempty
    ext y
    exact iff_false_intro (fun ⟨_, _, h, _⟩ => hst h)

end RicciFlow.Bamler.Volume
