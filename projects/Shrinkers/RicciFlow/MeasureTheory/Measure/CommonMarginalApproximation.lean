/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingIntegralBounds
import RicciFlow.MeasureTheory.Integral.CompactTargetBounds
import Mathlib.Topology.Instances.ENNReal.Lemmas
/-! # Integrated cost bounds through actual common-marginal approximations -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace MeasureTheory.Measure
universe u1 v1 w1 q1

/-- An actual fixed coupling satisfies an integrated target-cost bound when
actual approximating couplings share its second marginal, their terminal
spatial costs vanish, the cross costs satisfy triangle, all old coupling
costs have an eventual common bound, and the new costs have uniform compact
target control. Derive the full integral bound without moment assumptions. -/
theorem IsCoupling.lintegral_le_of_common_marginal_approximation
    {X : Type u1} [MeasurableSpace X]
    {Y : ℕ → Type v1} [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)]
    {Z : Type w1} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {V : Type q1} [PseudoMetricSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure X) (ν : ∀ n, Measure (Y n)) (σ : Measure Z)
    [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure σ]
    {q : Measure (X × Z)} (hq : q.IsCoupling μ σ)
    (p : ∀ n, Measure (Y n × Z)) (hp : ∀ n, (p n).IsCoupling (ν n) σ)
    (i : X → V) (hi : Measurable i) (j : ∀ n, Y n → V) (hj : ∀ n, Measurable (j n))
    (k : Z → V) (hk : Measurable k)
    (f : X × Z → ℝ≥0∞) (hf : Measurable f)
    (g : ∀ n, Y n × Z → ℝ≥0∞) (hg : ∀ n, Measurable (g n))
    (h : ∀ n, X × Y n → ℝ≥0∞) (hh : ∀ n, Measurable (h n))
    (B : ℝ≥0∞)
    (htri : ∀ n x y z, f (x, z) ≤ h n (x, y) + g n (y, z))
    (hbound : ∀ᶠ n in atTop, ∀ r : Measure (X × Y n), r.IsCoupling μ (ν n) →
      (∫⁻ z, h n z ∂r) ≤ (∫⁻ z, edist (i z.1) (j n z.2) ∂r) + B)
    (hlim : Tendsto (fun n => ∫⁻ z, edist (j n z.1) (k z.2) ∂p n) atTop (𝓝 0))
    (hcompact : ∀ K : Set Z, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ y : Y n, ∀ z ∈ K,
        g n (y, z) ≤ edist (j n y) (k z) + ENNReal.ofReal ε) :
    (∫⁻ z, f z ∂q) ≤ (∫⁻ z, edist (i z.1) (k z.2) ∂q) + B := by
  classical
  let : IsProbabilityMeasure q := hq.isProbabilityMeasure
  let : ∀ n, IsProbabilityMeasure (p n) := fun n => (hp n).isProbabilityMeasure
  let d (z : X × Z) := edist (i z.1) (k z.2)
  let dn (n : ℕ) (z : Y n × Z) := edist (j n z.1) (k z.2)
  let en (n : ℕ) (z : X × Y n) := edist (i z.1) (j n z.2)
  have hd : Measurable d := (hi.comp measurable_fst).edist (hk.comp measurable_snd)
  have hdn (n : ℕ) : Measurable (dn n) :=
    (hj n |>.comp measurable_fst).edist (hk.comp measurable_snd)
  have hen (n : ℕ) : Measurable (en n) :=
    (hi.comp measurable_fst).edist (hj n |>.comp measurable_snd)
  apply lintegral_le_of_compact_target_bounds q Prod.snd measurable_snd f hf
  intro K hK
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hR : Tendsto (fun n => (((∫⁻ z, d z ∂q) + ∫⁻ z, dn n z ∂p n) + B) +
      ((∫⁻ z, dn n z ∂p n) + (ε : ℝ≥0∞))) atTop
        (𝓝 (((∫⁻ z, d z ∂q) + B) + ε)) := by
    simpa only [add_zero, zero_add] using
      ((tendsto_const_nhds.add hlim).add tendsto_const_nhds).add (hlim.add tendsto_const_nhds)
  apply ge_of_tendsto hR
  filter_upwards [hbound, hcompact K hK ε hεR] with n hbn hcn
  obtain ⟨r, hr, hcost⟩ := exists_isCoupling_with_common_second_integral_bounds μ (ν n) σ hq (hp n)
  have hspatial : (∫⁻ z, en n z ∂r) ≤ (∫⁻ z, d z ∂q) + ∫⁻ z, dn n z ∂p n := by
    apply (hcost d (dn n) (en n) hd (hdn n) (hen n)).1
    intro x y z
    exact (edist_triangle (i x) (k z) (j n y)).trans_eq
      (congrArg (fun a => edist (i x) (k z) + a) (edist_comm (k z) (j n y)))
  have hkernel := (hcost f (g n) (h n) hf (hg n) (hh n)).2 K hK.measurableSet (htri n)
  have hsmall : (∫⁻ z, (Prod.snd ⁻¹' K).indicator (g n) z ∂p n) ≤
      (∫⁻ z, dn n z ∂p n) + (ε : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ z, dn n z + (ε : ℝ≥0∞) ∂p n := by
        apply lintegral_mono
        intro z
        by_cases hz : z.2 ∈ K
        · simpa only [Set.indicator, mem_preimage, ite_eq_left hz, ENNReal.ofReal_coe_nnreal]
            using hcn z.1 z.2 hz
        · simp only [Set.indicator, mem_preimage, ite_eq_right hz, zero_le]
      _ = _ := by rw [lintegral_add_left (hdn n), lintegral_const]; simp
  exact hkernel.trans (add_le_add
    ((hbn r hr).trans (add_le_add hspatial le_rfl)) hsmall)
end MeasureTheory.Measure
