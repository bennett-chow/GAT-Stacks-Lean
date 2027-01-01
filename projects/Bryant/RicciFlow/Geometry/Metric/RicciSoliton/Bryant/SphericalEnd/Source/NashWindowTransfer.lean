/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRetainedWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTestTransfer

/-! # Eventual entropy control from a fixed past interval of intrinsic tests

Every alleged bad subsequence retains an almost-everywhere good earlier time
on a further subsequence. Thus a variance bound on the compact flows and Nash
monotonicity to the requested gap yield a conclusion on the entire sequence.
-/
open Set Filter MeasureTheory Topology Bamler ProbabilityTheory
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal
noncomputable section
universe u v w
namespace BryantBlueprint

/-- The Perelman potential of the actual regular-part kernel on one earlier slice. -/
abbrev intrinsicEarlierPotential {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x : F.SpaceTime) (s : I) : F.Slice s → ℝ :=
  perelmanPotential n ((x.time : ℝ)-s) (fun y => F.regularPartHeatKernel x ⟨s,y⟩)

/-- A bounded test integrated against the actual recentered transition law. -/
abbrev intrinsicEarlierTest {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x : F.SpaceTime) (s : I) (h : s < x.time) (G : BoundedPotentialTest) : ℝ :=
  ∫ y, G.test (intrinsicEarlierPotential F n x s y) ∂F.kernel s x.time h.le x.point

/-- The intrinsic Nash integral at one earlier slice. -/
abbrev intrinsicEarlierNash {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x : F.SpaceTime) (s : I) (h : s < x.time) : ℝ :=
  kernelNashIntegral F n s x.time h x.point (fun y => F.regularPartHeatKernel x ⟨s,y⟩)

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) U} {H : ℝ≥0}

/-- A Euclidean pair of tests passing at almost every regular-mass time of a
nonempty past interval forces the whole sequence's upper comparisons to exceed
the requested Nash threshold. The upper comparisons can be the original closed
pointed Nash entropies at one smaller positive scale. -/
theorem eventually_nash_gt_of_past_test_window
    (hS : Setting P C J H) (x : ∀ o, (P o).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J₀)
    (n : ℕ) {Λ : Type w} (K : Λ → ConvergenceChart P C J)
    {A B : BoundedPotentialTest} {V q : ℝ} (hdet : DetectMeanBound.{u} A B V q)
    {lo hi d : ℝ} (hlh : lo < hi) (hd : 0 ≤ d) (hhi : hi + d ≤ (x none).time)
    (hdom : Ioo lo hi ⊆ I none) (N : ℕ → ℝ)
    (hgood : ∀ᵐ s ∂volume.restrict (Ioo lo hi), ∀ hs : s ∈ (P none).times,
      ∀ hlt : s < (x none).time,
        let r : (P none).times := ⟨s,hs⟩
        let F := (P none).flow
        (∀ᵐ y ∂F.kernel r (x none).time hlt.le (x none).point,
          0 < F.regularPartHeatKernel (x none) ⟨r,y⟩ ∧
            ∃ i : Λ, ∃ h : s ∈ interior (K i).lim.times, ∃ p : (K i).lim.Carrier,
              (K i).lim.slice ⟨s,interior_subset h⟩ p = y) ∧
        A.threshold < intrinsicEarlierTest F n (x none) r hlt A ∧
        B.threshold < intrinsicEarlierTest F n (x none) r hlt B)
    (hsq : ∀ i, ∀ r : (P (some i)).times, (r : ℝ) ∈ Ioo lo hi → ∀ h : r < (x (some i)).time,
      MemLp (intrinsicEarlierPotential (P (some i)).flow n (x (some i)) r) 2
        ((P (some i)).flow.kernel r (x (some i)).time h.le (x (some i)).point))
    (hvariance : ∀ s ∈ Ioo lo hi, ∀ᶠ i in atTop, ∀ hs : s ∈ (P (some i)).times,
      ∀ h : s < (x (some i)).time,
        let r : (P (some i)).times := ⟨s,hs⟩
        variance (intrinsicEarlierPotential (P (some i)).flow n (x (some i)) r)
          ((P (some i)).flow.kernel r (x (some i)).time h.le (x (some i)).point) ≤ V)
    (hupper : ∀ s ∈ Ioo lo hi, ∀ᶠ i in atTop, ∀ hs : s ∈ (P (some i)).times,
      ∀ h : s < (x (some i)).time, s + d < (x (some i)).time →
        intrinsicEarlierNash (P (some i)).flow n (x (some i)) ⟨s,hs⟩ h ≤ N i) :
    ∀ᶠ i in atTop, q-n/2 < N i := by
  by_contra hb
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  obtain ⟨κ,hκ,s,hs,hG,hsetting,hcommon,hgap⟩ := exists_retained_subsequence_in_past_window
    hS hx.1 hlh hhi hdom hgood φ hφ
  let j := φ ∘ κ
  have hj : StrictMono j := hφ.comp hκ
  let y (o : Option ℕ) := x (o.map j)
  have hgap' (o : Option ℕ) : s < (y o).time := by
    cases o with
    | none => exact lt_of_lt_of_le hs.2 ((le_add_of_nonneg_right hd).trans hhi)
    | some i => exact lt_of_le_of_lt (le_add_of_nonneg_right hd) (hgap i)
  have hr (o : Option ℕ) : s ∈ (P (o.map j)).times := C.subset_domain _ (hcommon o)
  have hfull := hG (hr none) (hgap' none)
  have hsvar := hj.tendsto_atTop.eventually (hvariance s hs)
  have hnu := eventually_kernelNashIntegral_gt_of_two_tests
    (hS.comp_strictMono hj) y (hx.comp_strictMono hj) n hcommon hgap' hsetting
    (fun a => (K a).comp hj) hdet (fun i => hsq _ _ hs (hgap' (some i)))
    (hsvar.mono fun i hi => hi (hr (some i)) (hgap' (some i))) hfull.1 hfull.2.1 hfull.2.2
  have hmon := hj.tendsto_atTop.eventually (hupper s hs)
  obtain ⟨i,hNi,hMi⟩ := (hnu.and hmon).exists
  exact hbad (κ i) (hNi.trans_le (hMi (hr (some i)) (hgap' (some i)) (hgap i)))

end BryantBlueprint
