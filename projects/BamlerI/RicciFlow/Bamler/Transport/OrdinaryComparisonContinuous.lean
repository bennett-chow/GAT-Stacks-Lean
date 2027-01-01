/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.OrdinaryComparison
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatCutoffContinuous

/-!
# Continuous constants for ordinary and transport neighborhood comparison

Corollary 9.6 requires continuous dependence even when both durations vanish.
The independent numerical cap `1 + Tm + Tp` stays positive while the actual
flow, curvature region and SAME kernel retain their original time windows.
This completes the continuous-constant receiver in the actual Ricci setting;
the printed super-Ricci scope is a separate, unresolved source obligation.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Transport

/-- Joint continuity of the existing local-kernel coefficient on positive radii. -/
theorem continuousOn_localKernelLocationConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => localKernelLocationConstant n p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  unfold localKernelLocationConstant
  exact continuous_localHeatCutoffOuterRadius.continuousOn.add
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.div (continuousOn_localHeatCutoffCoreRadius n)
        (fun p hp => (localHeatCutoffCoreRadius_pos n hp.1).ne')))

/-- Joint continuity of the existing worldline coefficient for positive radius
and positive numerical duration cap, with arbitrary curvature parameter. -/
theorem continuousOn_localWorldlineUniformConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => localWorldlineUniformConstant n p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (univ ×ˢ Ioi 0)) := by
  let Q : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ (univ ×ˢ Ioi 0)
  have ht : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sqrt p.2.2) Q := by fun_prop
  have hkt : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1 * p.2.2) Q := by fun_prop
  have hnum : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      Real.exp (-(p.2.1 * p.2.2)) * p.1) Q := by fun_prop
  have hβ := hnum.div ht (fun p hp => (Real.sqrt_pos.mpr hp.2.2).ne')
  have hmap : MapsTo (fun p : ℝ × ℝ × ℝ =>
      (Real.exp (-(p.2.1 * p.2.2)) * p.1 / Real.sqrt p.2.2, p.2.1 * p.2.2))
      Q (Ioi 0 ×ˢ univ) := by
    intro p hp
    exact ⟨div_pos (mul_pos (Real.exp_pos _) hp.1) (Real.sqrt_pos.mpr hp.2.2), mem_univ _⟩
  exact ((continuousOn_localKernelLocationConstant n).comp (hβ.prodMk hkt) hmap).mul ht

/-- One numerical threshold family, chosen before all flow geometry and kernels.
The independent cap stays positive at both zero-duration faces. -/
def ordinaryComparisonContinuousThreshold (n : ℕ) (α A K Tm Tp : ℝ) : ℝ :=
  max (ordinaryComparisonForwardCapThreshold n α A K (1 + Tm + Tp))
    (ordinaryComparisonReverseCapThreshold n A K (1 + Tm + Tp))

/-- Joint continuity of the SAME threshold family, including zero curvature and
both zero-duration faces. The unused size constraints on `A,K` are unnecessary
for continuity itself. Parameters are ordered `(α,A,K,Tm,Tp)`. -/
theorem continuousOn_ordinaryComparisonContinuousThreshold (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ordinaryComparisonContinuousThreshold n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Ioi 0 ×ˢ (univ ×ˢ (univ ×ˢ (Ici 0 ×ˢ Ici 0)))) := by
  let Q : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Ioi 0 ×ˢ (univ ×ˢ (univ ×ˢ (Ici 0 ×ˢ Ici 0)))
  have hU : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => 1 + p.2.2.2.1 + p.2.2.2.2) :=
    by fun_prop
  have hUpos (p : ℝ × ℝ × ℝ × ℝ × ℝ) (hp : p ∈ Q) :
      0 < 1 + p.2.2.2.1 + p.2.2.2.2 := by
    have hm := hp.2.2.2.1
    have hf := hp.2.2.2.2
    change 0 ≤ p.2.2.2.1 at hm
    change 0 ≤ p.2.2.2.2 at hf
    linarith
  have hK : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.1) := by fun_prop
  have hA : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1) Q := by fun_prop
  have hmα : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.2.1, 1 + p.2.2.2.1 + p.2.2.2.2)) :=
    continuous_fst.prodMk (hK.prodMk hU)
  have hm1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ((1 : ℝ), p.2.2.1, 1 + p.2.2.2.1 + p.2.2.2.2)) :=
    continuous_const.prodMk (hK.prodMk hU)
  have hmapsα : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.2.1, 1 + p.2.2.2.1 + p.2.2.2.2)) Q (Ioi 0 ×ˢ (univ ×ˢ Ioi 0)) := by
    intro p hp
    change 0 < p.1 ∧ p.2.2.1 ∈ (univ : Set ℝ) ∧ 0 < 1 + p.2.2.2.1 + p.2.2.2.2
    exact ⟨hp.1, mem_univ _, hUpos p hp⟩
  have hmaps1 : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ((1 : ℝ), p.2.2.1, 1 + p.2.2.2.1 + p.2.2.2.2)) Q
      (Ioi 0 ×ˢ (univ ×ˢ Ioi 0)) := by
    intro p hp
    change 0 < (1 : ℝ) ∧ p.2.2.1 ∈ (univ : Set ℝ) ∧ 0 < 1 + p.2.2.2.1 + p.2.2.2.2
    exact ⟨zero_lt_one, mem_univ _, hUpos p hp⟩
  have hwα := (continuousOn_localWorldlineUniformConstant n).comp hmα.continuousOn hmapsα
  have hw1 := (continuousOn_localWorldlineUniformConstant n).comp hm1.continuousOn hmaps1
  have he : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      Real.exp (p.2.2.1 * (1 + p.2.2.2.1 + p.2.2.2.2))) Q := by fun_prop
  have hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ordinaryComparisonForwardCapThreshold n p.1 p.2.1 p.2.2.1
        (1 + p.2.2.2.1 + p.2.2.2.2)) Q := by
    unfold ordinaryComparisonForwardCapThreshold ordinaryTransportCoefficient
    exact (hA.add continuousOn_const).sup
      ((continuousOn_const.mul ((continuousOn_const.mul hwα).add (he.mul hA))).add
        continuousOn_const)
  have hg : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ordinaryComparisonReverseCapThreshold n p.2.1 p.2.2.1
        (1 + p.2.2.2.1 + p.2.2.2.2)) Q := by
    unfold ordinaryComparisonReverseCapThreshold
    exact (hA.add continuousOn_const).sup
      (he.mul (((continuousOn_const.mul hA).add (continuousOn_const.mul hw1)).add
        continuousOn_const))
  exact hf.sup hg

/-- The chosen continuous threshold is strictly larger than one. -/
theorem one_lt_ordinaryComparisonContinuousThreshold (n : ℕ) {α A K Tm Tp : ℝ}
    (hA : 0 < A) : 1 < ordinaryComparisonContinuousThreshold n α A K Tm Tp := by
  have hfirst : A + 1 ≤ ordinaryComparisonForwardCapThreshold n α A K (1 + Tm + Tp) :=
    le_max_left _ _
  exact (by linarith : 1 < A + 1).trans_le
    (hfirst.trans (le_max_left _ _))

end RicciFlow.Bamler.Transport

universe u v w
namespace RicciFlow.Bamler.Transport
/-- The SAME continuous numerical family works before every actual Ricci flow,
original ambient kernel and scale, with both original forward alternatives and
the reverse inclusion. No flow or curvature window is enlarged by the cap. -/
theorem ordinary_transport_neighborhoods_of_continuous_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A K Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
  1 < ordinaryComparisonContinuousThreshold n α A K Tm Tp ∧
  ∀ A' : ℝ, ordinaryComparisonContinuousThreshold n α A K Tm Tp ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {a b : ℝ} {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn S →
    Icc a b ⊆ D.carrier →
    Ioo a b ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric a b →
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (r : ℝ), 0 < r → a ≤ p.2.1 - Tm * r ^ 2 →
    (((∀ q ∈ ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) ∨
      (∀ q ∈ transportNeighborhood S.base.metric kernel hkernel p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2)) →
      ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        transportNeighborhood S.base.metric kernel hkernel p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2)) ∧
    ((∀ q ∈ ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) →
      transportNeighborhood S.base.metric kernel hkernel p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2)) := by
  intro n hn α A K Tm Tp hα hαA hK hm hp
  let T := 1 + Tm + Tp
  have hT : 0 < T := by dsimp only [T]; linarith
  have hcap : Tm + Tp ≤ T := by dsimp only [T]; linarith
  let F := ordinaryComparisonForwardCapThreshold n α A K T
  let G := ordinaryComparisonReverseCapThreshold n A K T
  refine ⟨one_lt_ordinaryComparisonContinuousThreshold n (hα.trans_le hαA), ?_⟩
  intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim a b D S hS hslab hreg hg
    kernel hkernel p r hr ha
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  constructor
  · intro hRic
    exact ordinaryNeighborhood_subset_transportNeighborhood_of_duration_cap
      S hS hr hα hαA hK hm hp hT hcap
      (by simpa only [hdim] using (le_max_left F G).trans hA')
      hslab hreg hg kernel hkernel p ha hRic
  · intro hRic
    exact transportNeighborhood_subset_ordinaryNeighborhood_of_duration_cap
      S hS hr (hα.trans_le hαA) hK hm hp hT hcap
      (by simpa only [hdim] using (le_max_right F G).trans hA')
      hslab hreg hg kernel hkernel p ha hRic
end RicciFlow.Bamler.Transport
