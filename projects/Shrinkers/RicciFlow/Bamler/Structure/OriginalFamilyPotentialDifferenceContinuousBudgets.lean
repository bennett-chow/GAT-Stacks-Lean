/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousAdmissibleBounds
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceLocalUniformBudgets

/-! # Continuous budgets for original potential-difference families -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure
universe u v w z
private local instance {X : Type w} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type w} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Original-family small and large budgets admit simultaneous continuous numerical choices. -/
theorem exists_continuous_original_family_potentialDifference_budgets :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    let X := {z : ℝ × ℝ × ℝ × ℝ //
      z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
    ∃ C : C(X, ℝ), (∀ x, 1 < C x) ∧
      ∃ δbar : C(X × {«ω» : ℝ // 0 < «ω»}, ℝ),
      ∃ hδbar : ∀ z, δbar z ∈ Ioc (0 : ℝ) (1 / 10),
      ∀ (x : X) («ω» : {r : ℝ // 0 < r}),
      let Y := x.1.1
      let D := x.1.2.1
      let θ := x.1.2.2.1
      let L := x.1.2.2.2
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      ∀ {ι : Type z} {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * θ)
        (hsmall : δ ≤ δbar (x, «ω»))
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδbar (x, «ω»)).2
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      ∀ (α : ℝ), α ∈ Icc (0 : ℝ) (α₀ / 4) → ∀ i,
      let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      let F := fun t => ∫ x,
        ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      let G := fun t => ∫ x,
        ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
          (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
          (deriv (fun z => u z x) t) ^ 2) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      (IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ «ω».1) ∧
      IntegrableOn G (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), G t) ≤ C x := by
  intro n hn α₀ κ X
  let P : X → ℝ → ℝ → ℝ → Prop := fun x B acc d =>
    ∃ hcap : d ≤ (1 : ℝ) / 10,
      let Y := x.1.1
      let D := x.1.2.1
      let θ := x.1.2.2.1
      let L := x.1.2.2.2
      ∀ {E : Type u} {H : Type v} {M : Type w}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (hdim : Module.finrank ℝ E = n),
      letI : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
      (hinterval : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier),
      let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
      let hK := isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hinterval
        hflow.metric_local_extension
      ∀ {ι : Type z} {δ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι)
        (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
        (horder : ∀ i, U i₀ ≤ U i) (_hgap : ∀ i, U i - U i₀ ≤ κ * θ)
        (hsmall : δ ≤ d)
        (_hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)),
      let T := U i₀
      let a := splittingStart T δ 1
      let haT : a < T := sub_lt_self T
        (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
      let haU : ∀ i, splittingStart (U i) δ 1 < U i := fun i => sub_lt_self (U i)
        (mul_pos (inv_pos.mpr (h i).epsilon_pos) (sq_pos_of_pos (h i).radius_pos))
      let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i => hinterval.out
        ((h i₀).time_domain ⟨le_rfl, haT.le⟩) ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
      let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
      let hav : a ≤ T - 10 := by
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans hcap
        have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
        norm_num at hinv
        simpa only [a, splittingStart, one_pow, mul_one] using sub_le_sub_left hinv T
      let haw : a ≤ T - 1 := hav.trans (by linarith)
      let hwT : T - 1 ≤ T := by linarith
      let hvT : T - 10 ≤ T := by linarith
      (∀ i, (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K (hKs i)
          haw (hwT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs i)
          hav hvT (horder i) (p i₀))).toReal ≤ D) →
      Icc (T - L) (T - θ) ⊆ J.carrier ∧
      ∀ (α : ℝ), α ∈ Icc (0 : ℝ) (α₀ / 4) → ∀ i,
      let g := S.base.metric
      let u := kernelPotentialDifference g K T (U i) 1 (p i₀) (p i)
      let F := fun t => ∫ x,
        ((Real.sqrt (T - t))⁻¹ * |deriv (fun z => u z x) t| +
          normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      let G := fun t => ∫ x,
        ((T - t)⁻¹ ^ 5 * (u t x) ^ 8 +
          (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
          (deriv (fun z => u z x) t) ^ 2) *
            Real.exp (α * kernelPotential g K t T (p i₀) x)
              ∂conjugateKernelMeasure g K T (p i₀) t
      (IntegrableOn F (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), F t) ≤ acc) ∧
      IntegrableOn G (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), G t) ≤ B
  have hmono : ∀ {x : X} {B B' acc acc' d d' : ℝ},
      B ≤ B' → acc ≤ acc' → d' ≤ d → P x B acc d → P x B' acc' d' := by
    intro x B B' acc acc' d d' hBB haa hdd hP
    rcases hP with ⟨hcap, hgeom⟩
    refine ⟨hdd.trans hcap, ?_⟩
    intro Y D θ L E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
    dsimp only
    intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
    have hh := hgeom (I := I) hdim S hinterval hregular hflow U p i₀ h horder hgap
      (hsmall.trans hdd) hanchor hD
    refine ⟨hh.1, ?_⟩
    intro α hα i
    have hi := hh.2 α hα i
    exact ⟨⟨hi.1.1, hi.1.2.trans haa⟩, hi.2.1, hi.2.2.trans hBB⟩
  have hlocal : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ B : ℝ, ∀ (acc : ℝ), 0 < acc →
        ∃ d : ℝ, 0 < d ∧ ∀ y ∈ V, P y B acc d := by
    intro x
    obtain ⟨V, hV, hxV, B, _, hcut⟩ :=
      exists_locally_uniform_original_family_potentialDifference_budgets.{u, v, w, z} n hn x
    refine ⟨V, hV, hxV, B, ?_⟩
    intro acc hacc
    obtain ⟨d, hd, hbound⟩ := hcut acc hacc
    refine ⟨d, hd.1, ?_⟩
    intro y hy
    exact ⟨hd.2, hbound y hy⟩
  obtain ⟨C, hC, d, hgood⟩ :=
    TopologicalSpace.exists_continuous_admissible_bounds_of_locally_uniform
      P hmono hlocal (1 / 10) (by norm_num)
  have hd : ∀ q, d q ∈ Ioc (0 : ℝ) (1 / 10) := fun q => (hgood q.1 q.2).1
  refine ⟨C, hC, d, hd, ?_⟩
  intro x acc
  rcases (hgood x acc).2 with ⟨hcap, hgeom⟩
  exact hgeom

end RicciFlow.Bamler.Structure
