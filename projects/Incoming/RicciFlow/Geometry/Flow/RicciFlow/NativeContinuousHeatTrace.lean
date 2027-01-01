/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential

/-! # Bounded heat with a continuous initial trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded heat path up to every proper endpoint. The continuous
initial function is separate from the smooth interior slices. -/
def nativeContinuousHeat {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s T : ℝ) (U : ℝ → M → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Ico s T ×ˢ (univ : Set M)) ∧
  (∃ u, nativeInteriorHeat S s T u ∧ ∀ t ∈ Ioo s T, ∀ x, U t x = u t x) ∧
  ∀ b ∈ Ioo s T, ∃ C : ℝ, ∀ t ∈ Ioc s b, ∀ x, |U t x| ≤ C

/-- Positive comparison for continuous initial traces on the original source.
No common modulus or convergence uniform over the deleted set is required. -/
def nativeContinuousHeatTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, (∀ b ∈ Ioo s T, nativeForcingSlab S s b T) →
    (∀ c : ℝ, nativeContinuousHeat S s T (fun _ _ => c)) ∧
    ∀ U, nativeContinuousHeat S s T U →
      (∀ r ∈ Ico s T, nativeContinuousHeat S r T U) ∧
      (∀ h : C^∞⟮I, M; ℝ⟯, (∀ x, U s x = h x) →
        ∃ u, nativeInteriorHeat S s T u ∧ ∀ t ∈ Ico s T, ∀ x, u t x = U t x) ∧
      ∀ V, nativeContinuousHeat S s T V →
        (∀ c : ℝ, nativeContinuousHeat S s T (fun t x => U t x + c * V t x)) ∧
        ((∀ x, U s x ≤ V s x) → ∀ t ∈ Ico s T, ∀ x, U t x ≤ V t x)

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private profile_le profile_nonpos from
  RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval} {s T : ℝ} {U V : ℝ → M → ℝ}

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trace_later (S : SolutionOn (I := I) (M := M) D)
    (h : nativeContinuousHeat S s T U) (r : ℝ) (hr : r ∈ Ico s T) :
    nativeContinuousHeat S r T U := by
  obtain ⟨hc, ⟨u, hu, he⟩, hb⟩ := h
  have hm : Ioo r T ⊆ Ioo s T := Ioo_subset_Ioo_left hr.1
  refine ⟨hc.mono (prod_mono_left (Ico_subset_Ico_left hr.1)), ⟨u,
    ⟨hu.1.mono (prod_mono_left hm), fun t ht => hu.2 t (hm ht)⟩,
    fun t ht => he t (hm ht)⟩, ?_⟩
  intro b h'
  obtain ⟨C, hC⟩ := hb b (hm h')
  exact ⟨C, fun t ht => hC t ⟨hr.1.trans_lt ht.1, ht.2⟩⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trace_bundle (S : SolutionOn (I := I) (M := M) D)
    (h : nativeContinuousHeat S s T U) (f : Sc) (hf : ∀ x, U s x = f x) :
    ∃ u, nativeInteriorHeat S s T u ∧ ∀ t ∈ Ico s T, ∀ x, u t x = U t x := by
  obtain ⟨u, hu, he⟩ := h.2.1
  let v (t : ℝ) := if t = s then f else u t
  have hv (t : ℝ) (ht : s < t) : v t = u t := ite_eq_right ht.ne'
  refine ⟨v, ⟨hu.1.congr ?_, ?_⟩, ?_⟩
  · intro p hp
    exact congrArg (fun z : Sc => z p.2) (hv _ hp.1.1)
  · intro t ht x
    rw [hv _ ht.1]
    apply (hu.2 t ht x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht.1] with r hr
    exact congrArg (fun z : Sc => z x) (hv r hr)
  intro t ht x
  rcases ht.1.eq_or_lt with e | e
  · subst t
    simpa [v] using (hf x).symm
  rw [hv t e]
  exact (he t ⟨e, ht.2⟩ x).symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma trace_linear (S : SolutionOn (I := I) (M := M) D)
    (h : nativeContinuousHeat S s T U) (k : nativeContinuousHeat S s T V) (c : ℝ) :
    nativeContinuousHeat S s T (fun t x => U t x + c * V t x) := by
  obtain ⟨hu, ⟨u, ⟨hs, hd⟩, he⟩, hb⟩ := h
  obtain ⟨hv, ⟨v, ⟨hs', hd'⟩, he'⟩, hb'⟩ := k
  refine ⟨hu.add (continuousOn_const.mul hv), ⟨fun t => u t + c • v t,
    ⟨hs.add (contMDiffOn_const.mul hs'), ?_⟩, ?_⟩, ?_⟩
  · intro t ht x
    rw [Δ_g_add, laplace_scale]
    exact (hd t ht x).add ((hd' t ht x).const_mul c)
  · intro t ht x
    exact congrArg₂ (fun a b => a + c * b) (he t ht x) (he' t ht x)
  intro b ht
  obtain ⟨C, hC⟩ := hb b ht
  obtain ⟨A, hA⟩ := hb' b ht
  refine ⟨C + |c| * A, fun r hr x => (abs_add_le _ _).trans
    (add_le_add (hC r hr x) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA r hr x) (abs_nonneg c)

private lemma trace_nonpos (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (h : nativeContinuousHeat S s T U) (hz : ∀ x, U s x ≤ 0)
    {b : ℝ} (hb : b ∈ Ioo s T) (hg : nativeForcingSlab S s b T) (x : M) :
    U b x ≤ 0 := by
  obtain ⟨hc, ⟨u, hu, he⟩, hB⟩ := h
  obtain ⟨B, hB⟩ := hB b hb
  obtain ⟨hd, _, h₀, _, hp, hpp, _⟩ := rho_spec
  let W (t : ℝ) : Sc := if t = s then 0 else
    ⟨fun y => rho (u t y), hd.contMDiff.comp (u t).contMDiff⟩
  have hw (t : ℝ) (h' : s < t) (y : M) : W t y = rho (u t y) := by
    rw [show W t = _ from ite_eq_right h'.ne']
    rfl
  have hi : Ioc s b ⊆ Ioo s T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hs : s ∈ Ico s T := ⟨le_rfl, hb.1.trans hb.2⟩
  obtain ⟨hl, K, hk, hr⟩ := hg.2 s ⟨le_rfl, hb.1⟩
  have hW : W b x ≤ 0 := by
    refine native_bounded_comparison S hS s b K (max 0 B) (Ioo s T) hb.1 (hg.1 hs) hk
      isOpen_Ioo (Ioo_subset_Ico_self.trans hg.1) hi hl hr W ?_ ?_ ?_ ?_ ?_ x
    · have hm : Icc s b ⊆ Ico s T := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
      apply (hd.continuous.comp_continuousOn (hc.mono (prod_mono_left hm))).congr
      rintro ⟨t, y⟩ ⟨⟨ht, htb⟩, _⟩
      change W t y = rho (U t y)
      rcases ht.eq_or_lt with e | e
      · change s = t at e
        subst t
        simp [W, h₀ _ (hz y)]
      rw [hw t e, he t (hi ⟨e, htb⟩)]
    · exact (hd.contMDiff.comp_contMDiffOn hu.1).congr fun p ht => hw _ ht.1.1 _
    · simp [W]
    · intro t ht y
      rw [hw t ht.1, ← he t (hi ht)]
      exact (profile_le _).2.trans (max_le_max le_rfl (le_trans (le_abs_self _) (hB t ht y)))
    intro t ht y
    have hdt : HasDerivAt (fun r => W r y)
        (deriv rho (u t y) * ΔG (S.family.metric t) (u t) y) t := by
      apply (((hd.differentiable (by simp) _).hasDerivAt.comp t
        (hu.2 t (hi ht) y))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht.1] with r hr using hw r hr y
    rw [hdt.deriv]
    rw [show W t = _ from ite_eq_right ht.1.ne', Δ_g_comp_smooth _ _ rho hd]
    exact le_add_of_nonneg_right (mul_nonneg (hpp _) (metric_inner_self_nonneg _ y _))
  rw [hw b hb.1, ← he b hb] at hW
  exact profile_nonpos (le_antisymm hW (profile_le _).1)

/-- Restrict, extend a smooth initial slice when available, and compare
arbitrary continuous traces by a smooth convex profile of the difference. -/
theorem native_continuous_heat_trace {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeContinuousHeatTraceContract S := by
  intro hS s T hg
  constructor
  · intro c
    refine ⟨continuousOn_const, ⟨fun _ => ContMDiffMap.const c, ⟨contMDiffOn_const, ?_⟩,
      fun _ _ _ => rfl⟩, fun _ _ => ⟨|c|, fun _ _ _ => le_rfl⟩⟩
    intro t _ x
    rw [Δ_g_const]
    exact hasDerivAt_const t c
  intro U h
  refine ⟨trace_later S h, trace_bundle S h, fun V k => ⟨trace_linear S h k, ?_⟩⟩
  intro hu t ht x
  rcases ht.1.eq_or_lt with e | e
  · subst t
    exact hu x
  have hz (y) : U s y + -1 * V s y ≤ 0 := by linarith only [hu y]
  have hb : t ∈ Ioo s T := ⟨e, ht.2⟩
  have hc := trace_nonpos S hS (trace_linear S h k (-1)) hz hb (hg t hb) x
  linarith only [hc]

end DifferentialGeometry.PDE.RicciFlow
end
