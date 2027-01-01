/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierInteriorLocalization
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierDifference
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassFlow

/-! # Proper-barrier duality against arbitrary positive fundamental densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bounded nonnegative forward solutions satisfy duality against every
positive fundamental competitor. The right side is a nonnegative integral,
so infinite competitor mass requires no integrability assumption. -/
theorem IsConjugateFundamentalDensity.bounded_forward_duality_of_interior_smooth
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a l h C : ℝ} (hQ : 0 < Q) (hh : h < Q) (hC : 0 ≤ C)
    {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h,
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hla : l < a) (hah : a < h) (U : ℝ → M → ℝ)
    (hUc : ContinuousOn (Function.uncurry U) (Icc a h ×ˢ (univ : Set M)))
    (hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry U) (Ioo a h ×ˢ (univ : Set M)))
    (hbound : ∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 C)
    (hheat : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (U t) x) t) :
    ENNReal.ofReal (U h p) ≤ ∫⁻ x, ENNReal.ofReal (U a x) ∂ν a := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let B := conjugateFundamentalProperBarrier hn Q a
  have hB := (conjugateFundamentalProperBarrier_joint_smooth hn hQ a).mono
    (prod_mono (show Icc a h ⊆ Iio Q from fun t ht => ht.2.trans_lt hh) subset_rfl)
  have hslice (t : ℝ) (ht : t ∈ Ioo a h) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U t) := by
    apply contMDiffOn_univ.mp
    exact hU.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩)
  have hstep (ε : ℝ) (hε : 0 < ε) :
      ENNReal.ofReal (U h p-ε*B h p-ε) ≤ ∫⁻ x, ENNReal.ofReal (U a x) ∂ν a := by
    obtain ⟨φ,hφ⟩ := exists_conjugateBarrierPositivePart hε
    let z := fun t x => U t x-ε*B t x
    have hz : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (Function.uncurry z) (Ioo a h ×ˢ (univ : Set M)) :=
      hU.sub (contMDiffOn_const.mul (hB.mono (prod_mono Ioo_subset_Icc_self subset_rfl)))
    have hzc : ContinuousOn (Function.uncurry z) (Icc a h ×ˢ (univ : Set M)) :=
      hUc.sub (continuousOn_const.mul hB.continuousOn)
    have hzb : ∀ t ∈ Icc a h, ∀ x,
        z t x ≤ C-ε*scalarCanonicalPotential hn (t/Q) x := by
      intro t ht x
      have hb := (conjugateFundamentalProperBarrier_lower hn hQ ht.1
        (ht.2.trans_lt hh) x).2
      have hu := (hbound t ht x).2
      dsimp [z,B]
      nlinarith
    have hzh : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => z s x)
        (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
          (localSignScaledMetric hn Q hQ t) (z t) x) t := by
      intro t ht x
      exact conjugateFundamentalProperBarrier_sub_heat hn hdim hQ (ht.2.trans hh) U
        (hslice t ht) (hheat t ht) x
    have hflow := (localSignScaledMetric_isRicciFlowOn hn hQ).mono
      (show Icc a h ⊆ Iio Q from fun t ht => ht.2.trans_lt hh)
    have hpair := H.proper_localized_pairing_of_interior_smooth hn hQ hh hε hC hla hah hflow
      hφ z hzc hz hzb hzh
    obtain ⟨K,hK,hsupp⟩ := conjugateBarrierPositivePart_uniform_support hn hQ hh hε hC
      hφ z hzb
    have hc : Continuous (fun x => φ (z a x)) := by
      apply hφ.smooth.continuous.comp
      apply continuousOn_univ.mp
      exact hzc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ => ⟨⟨le_rfl,hah.le⟩,mem_univ y⟩)
    have hi := H.integrable_compact_test hrep ⟨hla,hah⟩ hc
      (HasCompactSupport.of_support_subset_isCompact hK (hsupp a ⟨le_rfl,hah.le⟩))
    have hpairν : φ (z h p) ≤ ∫ x, φ (z a x) ∂ν a := by
      rw [H.integral_eq_density hrep ⟨hla,hah⟩]
      exact hpair
    calc
      ENNReal.ofReal (U h p-ε*B h p-ε) ≤ ENNReal.ofReal (φ (z h p)) :=
        ENNReal.ofReal_le_ofReal (hφ.ge_sub _)
      _ ≤ ENNReal.ofReal (∫ x, φ (z a x) ∂ν a) := ENNReal.ofReal_le_ofReal hpairν
      _ = ∫⁻ x, ENNReal.ofReal (φ (z a x)) ∂ν a :=
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hφ.nonneg _)
      _ ≤ ∫⁻ x, ENNReal.ofReal (U a x) ∂ν a := lintegral_mono fun x => by
        apply ENNReal.ofReal_le_ofReal
        apply (hφ.le_pos _).trans
        apply max_le
        · have hb := (conjugateFundamentalProperBarrier_lower hn hQ le_rfl
            (hah.trans hh) x).1
          dsimp [z,B]
          nlinarith
        · exact (hbound a ⟨le_rfl,hah.le⟩ x).1
  have he : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun _ : ℕ => U h p) atTop (𝓝 (U h p)) := tendsto_const_nhds
  have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hc.sub (he.mul_const (B h p))).sub he)
  apply le_of_tendsto (by simpa only [zero_mul,sub_zero] using hl)
  exact Eventually.of_forall fun n => hstep _ (by positivity)

end RicciFlow.VolumeDichotomy
