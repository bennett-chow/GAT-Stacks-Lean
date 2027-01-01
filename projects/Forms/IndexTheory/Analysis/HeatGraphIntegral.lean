import IndexTheory.Analysis.HeatSymmetry
import IndexTheory.Analysis.LeviColumns

/-!
# Time integrals of heat operators in a closed graph

Integrating the strong heat equation first in time and then in space puts the time-averaged
heat operator in its closed graph. This requires no joint spatial bound on the graph's second
component: its time integral is exactly the difference of two continuous heat columns.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory.HeatSymmetry

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure X} [IsFiniteMeasure μ]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {E : ℝ → X → X → (V →L[ℝ] V)}
  {hE : ContinuousOn (fun q : ℝ × X × X => E q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)}
  {T β C : ℝ} {G : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V))}
  {Λ : X → V → ℝ → X →ᵇ V}

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
/-- The integrated strong heat equation belongs to the same closed graph. -/
theorem integral_col_mem (H : Hyp μ P hE T β C (G : Set ((X →ᵇ V) × (X →ᵇ V))) Λ)
    (hG : IsClosed (G : Set ((X →ᵇ V) × (X →ᵇ V)))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (y : X) (v : V) :
    (∫ s in a..b, col hE s y v, col hE a y v - col hE b y v) ∈ G := by
  have hsub : uIcc a b ⊆ Ioo 0 T := by
    rw [uIcc_of_le hab]
    exact fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hc : ContinuousOn (fun s => col hE s y v) (Ioo 0 T) :=
    fun s hs => (H.hstrong y v s hs).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun s => col hE s y v) volume a b :=
    (hc.mono hsub).intervalIntegrable
  have hΛi : IntervalIntegrable (Λ y v) volume a b :=
    ((H.hLc y v).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => H.hstrong y v s (hsub hs)) hΛi.neg
  rw [intervalIntegral.integral_neg] at hftc
  have hΛeq : (∫ s in a..b, Λ y v s) = col hE a y v - col hE b y v := by
    rw [← neg_inj, hftc]
    abel
  rw [← hΛeq, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine GraphDuhamel.integral_prod_mem G hG
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hΛi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact H.hmem y v s ⟨ha.trans hs.1, hs.2.trans_lt hb⟩

/-- The time integral of a heat operator lies in the closed graph, with second component the
initial heat value minus the final one. -/
theorem integral_opHat_mem (H : Hyp μ P hE T β C (G : Set ((X →ᵇ V) × (X →ᵇ V))) Λ)
    (hG : IsClosed (G : Set ((X →ᵇ V) × (X →ᵇ V)))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T)
    (u : X →ᵇ V) :
    (∫ s in a..b, KernelBCF.opHat μ E hE s u,
      KernelBCF.opHat μ E hE a u - KernelBCF.opHat μ E hE b u) ∈ G := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hab]
    exact fun s hs => ha.trans_le hs.1
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (X × X →ᵇ (V →L[ℝ] V)) := inferInstance
  have hi : IntervalIntegrable (Volterra.kernelHat E hE) volume a b :=
    ((KernelBCF.continuousOn_kernelHat hE).mono hsub).intervalIntegrable
  have hcol : ∀ s, 0 < s → ∀ y v,
      KernelBCF.kcol (Volterra.kernelHat E hE s) y v = col hE s y v := by
    intro s hs y v
    ext x
    rw [KernelBCF.kcol_apply, Volterra.kernelHat_apply hs, col_apply hs]
  have hm : ∀ y v, (KernelBCF.kcol (∫ s in a..b, Volterra.kernelHat E hE s) y v,
      KernelBCF.kcol (Volterra.kernelHat E hE a - Volterra.kernelHat E hE b) y v) ∈ G := by
    intro y v
    change (KernelBCF.kcolL y v (∫ s in a..b, Volterra.kernelHat E hE s),
      KernelBCF.kcolL y v (Volterra.kernelHat E hE a - Volterra.kernelHat E hE b)) ∈ G
    rw [← (KernelBCF.kcolL y v).intervalIntegral_comp_comm hi, map_sub]
    have hfirst : (∫ s in a..b, KernelBCF.kcolL y v (Volterra.kernelHat E hE s)) =
        ∫ s in a..b, col hE s y v := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hcol s (hsub hs) y v
    rw [hfirst]
    change (∫ s in a..b, col hE s y v,
      KernelBCF.kcol (Volterra.kernelHat E hE a) y v -
      KernelBCF.kcol (Volterra.kernelHat E hE b) y v) ∈ G
    rw [hcol a ha y v, hcol b (ha.trans_le hab) y v]
    exact integral_col_mem H hG ha hab hb y v
  have hm' := KernelBCF.kOp_mem μ G hG (∫ s in a..b, Volterra.kernelHat E hE s)
    (Volterra.kernelHat E hE a - Volterra.kernelHat E hE b) hm u
  have heq : KernelBCF.kOp μ (∫ s in a..b, Volterra.kernelHat E hE s) u =
      ∫ s in a..b, KernelBCF.opHat μ E hE s u := by
    exact ((KernelBCF.kOp μ).flip u).intervalIntegral_comp_comm hi |>.symm
  rw [heq, map_sub, sub_apply] at hm'
  exact hm'

end IndexTheory.HeatSymmetry
