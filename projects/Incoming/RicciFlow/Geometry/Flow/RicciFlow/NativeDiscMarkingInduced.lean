/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPartition

/-! # Finite induced volume with exact restrictions in every chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- One finite measure on the regular piece. Its restriction
to each chart is exactly the induced real volume in that chart. -/
def nativeDiscMarkingInducedVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∃ (j : ℕ) (K t : Set E) (μ : Measure E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K ∩ S) ∧
    ∃ (O V : t → Set E) (W : t → Set D) (G : t → D → E) (P : t → E → D),
      (⋃ a, V a) = K ∩ S ∧ Pairwise (fun a b => Disjoint (V a) (V b)) ∧
      ∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        Measurable (G a) ∧ Measurable (P a) ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (P a) z) ∧
        (∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ P a (G a b) = b) ∧
        MeasurableSet (V a) ∧ V a ⊆ O a ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Construct the finite volume and prove consistency on full open
charts by change of variables, including arbitrary Borel cuts of K. -/
def nativeDiscMarkingInducedContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingPartition S U x → nativeDiscMarkingInducedVolume S U x

open private jac_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceImmersion

private lemma parameter_mass {D ι : Type*} [MeasurableSpace D] [Countable ι]
    (ν : Measure D) (C : Set D) (hC : ν C < ⊤) (B : ι → Set D) (N : ℕ)
    (hm : ∀ a, MeasurableSet (B a)) (hs : ∀ a, B a ⊆ C)
    (hc : ∀ b, {a | b ∈ B a}.Finite ∧ {a | b ∈ B a}.ncard ≤ N) :
    (∑' a, ν (B a)) < ⊤ := by
  classical
  let f := fun a => (B a).indicator (1 : D → ℝ≥0∞)
  have hf (a) : Measurable (f a) := measurable_const.indicator (hm a)
  have hsum (b) : (∑' a, f a b) ≤ (N : ℝ≥0∞) := by
    obtain ⟨ht, hn⟩ := hc b
    rw [tsum_eq_sum (s := ht.toFinset) (fun a ha => by
      have ha' : b ∉ B a := fun h => ha (ht.mem_toFinset.mpr h)
      exact indicator_of_notMem ha' _)]
    rw [ncard_eq_toFinset_card _ ht] at hn
    calc
      _ ≤ ∑ _a ∈ ht.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun a _ => indicator_le_self (B a) (1 : D → ℝ≥0∞) b
      _ = (ht.toFinset.card : ℝ≥0∞) := by simp
      _ ≤ N := Nat.cast_le.mpr hn
  have he (a) : ν (B a) = ∫⁻ b in C, f a b ∂ν := by
    unfold f
    rw [lintegral_indicator_one (hm a), Measure.restrict_apply (hm a),
      inter_eq_self_of_subset_left (hs a)]
  simp_rw [he]
  rw [← lintegral_tsum (fun a => (hf a).aemeasurable)]
  apply lt_of_le_of_lt (lintegral_mono hsum)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hC

section
variable {j : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private def graph_jac (G : D → F) (b : D) : ℝ≥0∞ :=
  ENNReal.ofReal (fderiv ℝ G b).toLinearMap.normDet

variable [MeasurableSpace F]

private def graph_volume (G : D → F) (W : Set D) : Measure F :=
  Measure.map G ((volume.restrict W).withDensity (graph_jac G))

private lemma graph_volume_apply {G : D → F} (hg : Measurable G) (W : Set D)
    {A : Set F} (ha : MeasurableSet A) :
    graph_volume G W A = ∫⁻ b in W ∩ G ⁻¹' A, graph_jac G b := by
  unfold graph_volume
  rw [Measure.map_apply hg ha, withDensity_apply _ (hg ha), Measure.restrict_restrict (hg ha),
    inter_comm]

private lemma graph_volume_restrict {G : D → F} (hg : Measurable G) (W : Set D)
    {A : Set F} (ha : MeasurableSet A) :
    (graph_volume G W).restrict A = graph_volume G (W ∩ G ⁻¹' A) := by
  unfold graph_volume
  rw [Measure.restrict_map hg ha, restrict_withDensity (hg ha), Measure.restrict_restrict (hg ha),
    inter_comm]
end

section
variable {j : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma overlap_volume {S U V : Set F} {W L : Set D} {G H : D → F} {P : F → D}
    (hw : IsOpen W) (hv : IsOpen V) (hg : Measurable G) (hh : Measurable H)
    (h₁ : G '' W = S ∩ U) (h₂ : H '' L = S ∩ V) (hi : InjOn G W)
    (hd : ∀ b ∈ W, DifferentiableAt ℝ G b) (he : ∀ c ∈ L, DifferentiableAt ℝ H c)
    (hp : ∀ z ∈ V, DifferentiableAt ℝ P z) (hr : ∀ c ∈ L, P (H c) = c)
    {A : Set F} (ha : MeasurableSet A) (huv : A ⊆ U ∩ V) :
    graph_volume G W A = graph_volume H L A := by
  let R := W ∩ G ⁻¹' A
  let T := P ∘ G
  have hR : MeasurableSet R := hw.measurableSet.inter (hg ha)
  have hret {b : D} (hb : b ∈ W) (hb' : G b ∈ V) : T b ∈ L ∧ H (T b) = G b := by
    have hs : G b ∈ S ∩ U := h₁ ▸ (show G b ∈ G '' W from ⟨b, hb, rfl⟩)
    obtain ⟨c, hc, hc'⟩ := (show G b ∈ H '' L by rw [h₂]; exact ⟨hs.1, hb'⟩)
    have ht : T b = c := by rw [show T b = P (G b) from rfl, ← hc', hr c hc]
    exact ht.symm ▸ (show c ∈ L ∧ H c = G b from ⟨hc, hc'⟩)
  have hR' {b} (hb : b ∈ R) := hret hb.1 (huv hb.2).2
  have ht : T '' R = L ∩ H ⁻¹' A := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(hR' hb).1, show H (T b) ∈ A by rw [(hR' hb).2]; exact hb.2⟩
    · intro h
      have hs : H c ∈ S ∩ V := h₂ ▸ (show H c ∈ H '' L from ⟨c, h.1, rfl⟩)
      obtain ⟨b, hb, hb'⟩ := (show H c ∈ G '' W by rw [h₁]; exact ⟨hs.1, (huv h.2).1⟩)
      refine ⟨b, ⟨hb, show G b ∈ A by rw [hb']; exact h.2⟩, ?_⟩
      rw [show T b = P (G b) from rfl, hb', hr c h.1]
  have hin : InjOn T R := by
    intro b hb c hc hbc
    exact hi hb.1 hc.1 ((hR' hb).2.symm.trans ((congrArg H hbc).trans (hR' hc).2))
  have hdt (b) (hb : b ∈ R) : DifferentiableAt ℝ T b :=
    (hp _ (huv hb.2).2).comp _ (hd _ hb.1)
  rw [graph_volume_apply hg _ ha, graph_volume_apply hh _ ha, ← ht,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hR
      (f' := fderiv ℝ T) (fun b hb => (hdt b hb).hasFDerivAt.hasFDerivWithinAt) hin]
  apply setLIntegral_congr_fun hR
  intro b hb
  have hid : H ∘ T =ᶠ[𝓝 b] G := by
    filter_upwards [hw.mem_nhds hb.1, (hd b hb.1).continuousAt.preimage_mem_nhds
      (hv.mem_nhds (huv hb.2).2)] with c hc hc'
    exact (hret hc hc').2
  have hj := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (he _ (hR' hb).1) (hdt b hb)] at hj
  have hmul := LinearMap.normDet_comp_of_finrank_eq (fderiv ℝ T b).toLinearMap
    (fderiv ℝ H (T b)).toLinearMap rfl
  rw [LinearMap.normDet_eq_abs_det, mul_comm] at hmul
  unfold graph_jac
  rw [← hj]
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal hmul
end

section
variable {j : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [OpensMeasurableSpace F] [Countable ι]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma glue_volume (S K : Set F) (O V : ι → Set F) (W : ι → Set D) (G : ι → D → F)
    (hk : MeasurableSet K) (hv : (⋃ a, V a) = K ∩ S)
    (hd : Pairwise (fun a b => Disjoint (V a) (V b))) (hm : ∀ a, MeasurableSet (V a))
    (hsub : ∀ a, V a ⊆ O a) (ho : ∀ a, IsOpen (O a)) (hg : ∀ a, Measurable (G a))
    (hgo : ∀ a, G a '' W a = S ∩ O a)
    (he : ∀ a c A, MeasurableSet A → A ⊆ O a ∩ O c →
      graph_volume (G a) (W a) A = graph_volume (G c) (W c) A) :
    let μ := Measure.sum fun a => (graph_volume (G a) (W a)).restrict (V a)
    (∀ᵐ z ∂μ, z ∈ K ∩ S) ∧
      ∀ a, μ.restrict (O a) = graph_volume (G a) (W a ∩ G a ⁻¹' K) := by
  intro μ
  have hms := MeasurableSet.iUnion hm
  constructor
  · rw [← hv, ae_iff]
    change μ (⋃ a, V a)ᶜ = 0
    unfold μ
    rw [Measure.sum_apply _ hms.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    rw [Measure.restrict_apply hms.compl, show (⋃ b, V b)ᶜ ∩ V a = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (mem_iUnion.mpr ⟨a, h.2⟩), measure_empty]
  intro a
  rw [← graph_volume_restrict (hg a) (W a) hk]
  ext A hA
  have hAo := hA.inter (ho a).measurableSet
  have hpart : (graph_volume (G a) (W a)).restrict K A =
      (graph_volume (G a) (W a)).restrict (⋃ c, V c) (A ∩ O a) := by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hAo,
      graph_volume_apply (hg a) _ (hA.inter hk), graph_volume_apply (hg a) _ (hAo.inter hms)]
    suffices W a ∩ G a ⁻¹' (A ∩ K) = W a ∩ G a ⁻¹' ((A ∩ O a) ∩ ⋃ c, V c) by rw [this]
    rw [hv]
    ext b
    constructor
    · rintro ⟨hb, h₁, h₂⟩
      have hh : G a b ∈ S ∩ O a := by rw [← hgo]; exact ⟨b, hb, rfl⟩
      exact ⟨hb, ⟨h₁, hh.2⟩, h₂, hh.1⟩
    · exact fun h => ⟨h.1, h.2.1.1, h.2.2.1⟩
  rw [hpart, Measure.restrict_iUnion_apply hd hm hAo, Measure.restrict_apply hA]
  unfold μ
  rw [Measure.sum_apply _ hAo]
  apply tsum_congr
  intro c
  rw [Measure.restrict_apply hAo, Measure.restrict_apply hAo]
  exact he c a _ (hAo.inter (hm c)) fun _ h => ⟨hsub c h.2, h.1.2⟩
end

section
variable {j : ℕ} {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [FiniteDimensional ℝ F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma finite_graph_mass (V : ι → Set F) (W B : ι → Set D) (G : ι → D → F)
    (hm : ∀ a, MeasurableSet (V a)) (hg : ∀ a, Measurable (G a))
    (hB : ∀ a, B a = W a ∩ G a ⁻¹' V a)
    (hn : ∀ a, ∀ b ∈ W a, ‖fderiv ℝ (G a) b‖ ≤ 3)
    (hs : (∑' a, volume (B a)) < ⊤) :
    IsFiniteMeasure (Measure.sum fun a => (graph_volume (G a) (W a)).restrict (V a)) := by
  let R := Metric.closedBall (0 : D →L[ℝ] F) 3
  have hc : IsCompact R := isCompact_closedBall _ _
  obtain ⟨L, hL⟩ := hc.bddAbove_image jac_cont.continuousOn
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := L)) hs)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [Measure.restrict_apply_univ, graph_volume_apply (hg a) _ (hm a), hB a,
    ← setLIntegral_const]
  apply setLIntegral_mono measurable_const
  intro b hb
  have hmem : fderiv ℝ (G a) b ∈ R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn a b hb.1
  exact ENNReal.ofReal_le_ofReal (hL ⟨_, hmem, rfl⟩)
end

/-- Sum the real induced volumes only on the disjoint pieces.
The total mass is finite and every original chart recovers the same measure. -/
theorem native_disc_marking_induced : nativeDiscMarkingInducedContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, N, K, t, hj, hK, hu, hx, ht, O, V, W, B, G, P, C, hc, hv, hd, hs, hn⟩ := h
  let : Countable t := ht.to_subtype
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hg (a) := (hs a).2.2.2.1
  have hp (a) := (hs a).2.2.2.2.2.1
  have hr (a) := (hs a).2.2.2.2.2.2.1
  have hV (a) := (hs a).2.2.2.2.2.2.2
  have hm (a) := (hV a).1
  have hB (a) := (hV a).2.2
  have hgo (a) := (hs a).2.2.1
  have he (a c : t) (A : Set E) (ha : MeasurableSet A) (hsub : A ⊆ O a ∩ O c) :
      graph_volume (G a) (W a) A = graph_volume (G c) (W c) A := by
    refine overlap_volume (P := P c) (hs a).2.1 (hs c).1 (hg a) (hg c) (hgo a) (hgo c)
      ?_ ?_ ?_ ?_ (fun b hb => (hr c b hb).2.2) ha hsub
    · intro b hb d hd' hbd
      exact (hr a b hb).2.2.symm.trans ((congrArg (P a) hbd).trans (hr a d hd').2.2)
    · exact fun b hb => ((hr a b hb).1.differentiableAt (by decide)).restrictScalars ℝ
    · exact fun b hb => ((hr c b hb).1.differentiableAt (by decide)).restrictScalars ℝ
    · exact fun z hz => ((hp c z hz).differentiableAt (by decide)).restrictScalars ℝ
  obtain ⟨ha, hμ⟩ := glue_volume S K O V W G hK.measurableSet hv hd hm
    (fun a => (hV a).2.1) (fun a => (hs a).1) hg hgo he
  refine ⟨j, K, t, _, hj, hK, hu, hx, ht, ?_, ha, O, V, W, G, P, hv, hd, ?_⟩
  · refine finite_graph_mass V W B G hm hg (fun a => (hB a).2.1) ?_
      (parameter_mass volume C hc.measure_lt_top B N (fun a => (hB a).1)
        (fun a => (hB a).2.2) hn)
    intro a b hb
    rw [((hr a b hb).1.differentiableAt (by decide)).fderiv_restrictScalars ℝ,
      ContinuousLinearMap.norm_restrictScalars]
    exact (hr a b hb).2.1
  intro a
  exact ⟨(hs a).1, (hs a).2.1, hgo a, hg a, (hs a).2.2.2.2.1, hp a,
    fun b hb => ⟨(hr a b hb).1, (hr a b hb).2.2⟩, hm a, (hV a).2.1, hμ a⟩

end DifferentialGeometry.PDE.RicciFlow
end
