/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousExtendedModulus
import RicciFlow.Bamler.Structure.OriginalFamilyPotentialDifferenceContinuousBudgets

/-! # An extended modulus for original potential-difference families -/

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

/-- A continuous extended modulus controls the original small budget under a fixed baseline. -/
theorem exists_original_family_potentialDifference_psi :
    ∀ (n : ℕ) (hn : 0 < n),
    let α₀ : ℝ := 1 / (5120 * ((n : ℝ) + 2))
    let κ := splittingWeightedComparisonGap n (α₀ / 2) α₀ / 2
    let X := {z : ℝ × ℝ × ℝ × ℝ //
      z.2.2.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2.2.1 ≤ z.2.2.2}
    let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
    ∃ C : C(X, ℝ), (∀ x, 1 < C x) ∧
      ∃ δ₀ : C(X, ℝ), ∃ hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10),
      ∃ Ψ : C(X × {r : ℝ // 0 < r}, ℝ≥0∞),
      (∀ z, 0 < Ψ z) ∧
      TendstoLocallyUniformly
        (fun s : {r : ℝ // 0 < r} => fun x => Ψ (x, s)) (fun _ => 0)
        (Filter.comap (fun s : {r : ℝ // 0 < r} => s.1) (𝓝[>] (0 : ℝ))) ∧
      (∀ (x : X) (s : {r : ℝ // 0 < r}), δ₀ x ≤ s.1 → Ψ (x, s) = ⊤) ∧
      ∀ x : X,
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
        (hsmall : δ ≤ δ₀ x)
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
        have hδ10 : δ ≤ 1 / 10 := hsmall.trans (hδ₀ x).2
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
        (ENNReal.ofReal (∫ t in (T - L)..(T - θ), F t)) ≤
          Ψ (x, ⟨δ, (h i₀).epsilon_pos⟩)) ∧
      IntegrableOn G (Icc (T - L) (T - θ)) ∧
        (∫ t in (T - L)..(T - θ), G t) ≤ C x := by
  intro n hn α₀ κ X
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  dsimp only
  let Ω := {r : ℝ // 0 < r}
  let one : Ω := ⟨1, zero_lt_one⟩
  obtain ⟨C, hC, d, hd, hfamily⟩ :=
    exists_continuous_original_family_potentialDifference_budgets.{u, v, w, z} n hn
  let δ₀ : C(X, ℝ) :=
    d.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X one))
  have hδ₀ : ∀ x, δ₀ x ∈ Ioc (0 : ℝ) (1 / 10) := fun x => hd (x, one)
  obtain ⟨Ψ, hΨ, hlimit, htop, hmajor⟩ :=
    TopologicalSpace.exists_continuous_positive_extended_modulus d (fun q => (hd q).1)
  refine ⟨C, hC, δ₀, hδ₀, Ψ, hΨ, hlimit, ?_, ?_⟩
  · exact fun x s hs => htop x s hs
  intro x E H M _ _ _ _ I _ _ _ _ _ _ _ hdim
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  intro J S hinterval hregular hflow ι δ U p i₀ h horder hgap hsmall hanchor hD
  have hbase := hfamily x one (I := I) hdim S hinterval hregular hflow U p i₀
    h horder hgap hsmall hanchor hD
  refine ⟨hbase.1, ?_⟩
  intro α hα i
  have hi := hbase.2 α hα i
  refine ⟨⟨hi.1.1, ?_⟩, hi.2⟩
  apply hmajor x ⟨δ, (h i₀).epsilon_pos⟩
  intro acc hacc
  have hh := hfamily x acc (I := I) hdim S hinterval hregular hflow U p i₀
    h horder hgap hacc hanchor hD
  exact ENNReal.ofReal_le_ofReal (hh.2 α hα i).1.2

end RicciFlow.Bamler.Structure
