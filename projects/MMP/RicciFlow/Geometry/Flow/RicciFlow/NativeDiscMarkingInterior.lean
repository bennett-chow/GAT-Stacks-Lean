/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingIntegral

/-! # Green on the regular piece for a single chart support -/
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

/-- One finite measure with compact Green for second tests supported
in one member of a cover. Only interior mass is used. -/
def nativeDiscMarkingLocalGreen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∃ (j : ℕ) (K t : Set E) (μ : Measure E) (v : E → Fin j → E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ (K ∩ S) ∩ interior K) ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ z ∈ K ∩ S, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[K ∩ S] x,
      ∃ (G : D → E) (b : D) (W : Set D), IsOpen W ∧ b ∈ W ∧ Measurable G ∧ G b = y ∧
        ContDiffAt ℝ 1 G b ∧ Function.Injective (fderiv ℝ G b) ∧
        Measure.map G ((volume.restrict W).withDensity
          (fun z => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
            (U := D) (V := E) (fderiv ℝ G z).toLinearMap))) ≤ μ) ∧
    ∃ O : t → Set E, K ∩ S ⊆ ⋃ a, O a ∧
      ∀ a, IsOpen (O a) ∧ ∀ f g : E → ℝ,
        (∀ z ∈ K ∩ S, ContDiffAt ℝ ∞ f z) → (∀ z ∈ K ∩ S, ContDiffAt ℝ ∞ g z) →
        (∃ C : Set E, IsCompact C ∧ C ⊆ (K ∩ S) ∩ interior K ∧ C ⊆ O a ∧
          ∀ z ∈ K ∩ S, g z ≠ 0 → z ∈ C) →
        Integrable (fun z => f z * nativeDiscPlaneTrace v g z) μ ∧
        Integrable (fun z => g z * nativeDiscPlaneTrace v f z) μ ∧
        (∫ z, f z * nativeDiscPlaneTrace v g z ∂μ) = ∫ z, g z * nativeDiscPlaneTrace v f z ∂μ

/-- Transfer Green on each graph to the common interior volume,
preserving the subcharts at regular points near the missing point. -/
def nativeDiscMarkingInteriorContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingParameterGreen S U x → nativeDiscMarkingLocalGreen S U x

open private graph_volume graph_volume_restrict graph_volume_apply graph_jac from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInduced
open private jac_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceImmersion
open private trace_integrable from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutStokes

section
variable {j : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma shrink_volume {G : D → F} {b : D} {W : Set D} {A : Set F} {μ : Measure F}
    [BorelSpace F] (hw : IsOpen W) (hb : b ∈ W) (hg : Measurable G)
    (hc : ContinuousAt G b) (ha : IsOpen A) (hba : G b ∈ A)
    (hle : graph_volume G W ≤ μ) :
    ∃ V : Set D, IsOpen V ∧ b ∈ V ∧ graph_volume G V ≤ μ.restrict A := by
  obtain ⟨V, hs, hv, hb'⟩ := mem_nhds_iff.mp
    (inter_mem (hw.mem_nhds hb) (hc.preimage_mem_nhds (ha.mem_nhds hba)))
  refine ⟨V, hv, hb', le_trans ?_ (Measure.restrict_mono (Subset.refl A) hle)⟩
  rw [graph_volume_restrict hg W ha.measurableSet]
  apply Measure.le_iff.mpr
  intro B hm
  rw [graph_volume_apply hg _ hm, graph_volume_apply hg _ hm]
  exact lintegral_mono_set (fun _ h => ⟨hs h.1, h.2⟩)

variable [BorelSpace F] [FiniteDimensional ℝ F]

private lemma integrate_chart {G : D → F} {R : Set D} {O : Set F} {μ : Measure F}
    (hg : Measurable G) (ho : IsOpen O) (he : μ.restrict O = graph_volume G R)
    (w u : F → ℝ) (hi : Integrable (fun z => w z * u z) μ)
    (hz : ∀ᵐ z ∂μ, z ∉ O → w z * u z = 0) :
    (∫ z, w z * u z ∂μ) =
      ∫ b in R, w (G b) * ((fderiv ℝ G b).toLinearMap.normDet * u (G b)) := by
  let H := fun z => w z * u z
  have h₁ : Integrable H (graph_volume G R) := he ▸ hi.mono_measure Measure.restrict_le_self
  have h₂ : H =ᵐ[μ] O.indicator H := by
    filter_upwards [hz] with z h
    by_cases h' : z ∈ O
    · rw [indicator_of_mem h']
    · rw [indicator_of_notMem h', show H z = 0 from h h']
  have hj : Measurable (graph_jac G) :=
    (jac_cont.measurable.comp (measurable_fderiv ℝ G)).ennreal_ofReal
  change (∫ z, H z ∂μ) = _
  rw [integral_congr_ae h₂, integral_indicator ho.measurableSet, he]
  unfold graph_volume at h₁ ⊢
  rw [integral_map hg.aemeasurable h₁.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hj.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    dsimp only [graph_jac, H]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _), mul_left_comm]
end

section
variable {j : ℕ} {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma trace_vanish {G : D → N} {b : D} {v : N → Fin j → N} {g : N → ℝ}
    (hG : ContDiffAt ℂ 2 G b) (hg : ContDiffAt ℝ ∞ g (G b))
    (hv : Submodule.span ℂ (range (v (G b))) =
      LinearMap.range (fderiv ℂ G b).toLinearMap)
    (hz : g ∘ G =ᶠ[𝓝 b] fun _ => 0) :
    nativeDiscPlaneTrace v g (G b) = 0 := by
  have he := (native_disc_pullback G g b hG (hg.of_le (by simp))).2
  have hd := (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold nativeDiscPlaneTrace
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : v (G b) i ∈ LinearMap.range (fderiv ℂ G b).toLinearMap := by
    rw [← hv]
    exact Submodule.subset_span (mem_range_self i)
  obtain ⟨u, hu⟩ := hi
  change fderiv ℂ G b u = v (G b) i at hu
  rw [← hu, ← he]
  simp [nativeDiscLevi, hd]

variable [FiniteDimensional ℂ N] [MeasurableSpace N] [BorelSpace N]

private lemma trace_supported {v : N → Fin j → N} {μ : Measure N} [IsFiniteMeasure μ]
    {C : Set N} (hC : IsCompact C) (hm : ∀ i, Measurable (fun z => v z i))
    (ho : ∀ z ∈ C, Orthonormal ℂ (v z)) {w u : N → ℝ}
    (hw : ∀ z ∈ C, ContDiffAt ℝ ∞ w z) (hu : ∀ z ∈ C, ContDiffAt ℝ ∞ u z)
    (hz : ∀ᵐ z ∂μ, z ∉ C → w z * nativeDiscPlaneTrace v u z = 0) :
    Integrable (fun z => w z * nativeDiscPlaneTrace v u z) μ := by
  have ha := ae_restrict_mem (μ := μ) hC.measurableSet
  have hi := trace_integrable v _ C hC ha hm (ha.mono ho) w u hw hu
  refine ((integrable_indicator_iff hC.measurableSet).mpr hi).congr ?_
  filter_upwards [hz] with z h
  by_cases hc : z ∈ C
  · rw [indicator_of_mem hc]
  · rw [indicator_of_notMem hc]
    exact (h hc).symm
end

/-- Keep the same frame and discard boundary mass. All nearby
subcharts can be shrunk into the interior. Off the support only
the tangential trace of the second test is needed. -/
theorem native_disc_marking_interior : nativeDiscMarkingInteriorContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, hs⟩ := h
  let : IsFiniteMeasure μ := hf
  let ν := μ.restrict (interior K)
  have hν : ∀ᵐ z ∂ν, z ∈ (K ∩ S) ∩ interior K :=
    (ae_restrict_of_ae ha).and (ae_restrict_mem isOpen_interior.measurableSet)
  refine ⟨j, K, t, ν, v, hj, hK, hu, hx, ht, inferInstance, hν, hm, ho, ?_, O, hc, ?_⟩
  · filter_upwards [hl, nhdsWithin_le_nhds (interior_mem_nhds.mpr hx)] with y hy hy'
    obtain ⟨H, b, V, hv, hb, hg, he, hd, hin, hle⟩ := hy
    obtain ⟨V', hv', hb', hle'⟩ := shrink_volume hv hb hg hd.continuousAt isOpen_interior
      (he.symm ▸ hy' : H b ∈ interior K) hle
    exact ⟨H, b, V', hv', hb', hg, he, hd, hin, hle'⟩
  have hgs (a) {b} (hb : b ∈ W a) : G a b ∈ S ∩ O a := by
    rw [← (hs a).2.2.1]
    exact ⟨b, hb, rfl⟩
  intro a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hY, hQ, h₈⟩ := hs a
  refine ⟨h₁, ?_⟩
  intro f g hF hH hsupport
  obtain ⟨C, hC, hsub, hCO, hcg⟩ := hsupport
  have hz (z) (hz : z ∈ (K ∩ S) ∩ interior K) (hn : z ∉ C) :
      nativeDiscPlaneTrace v g z = 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hz.1)
    obtain ⟨_, hw, he, _, _, _, hd, _⟩ := hs i
    have hz' : z ∈ G i '' W i := by rw [he]; exact ⟨hz.1.2, hi⟩
    obtain ⟨b, hb, rfl⟩ := hz'
    have hG := (hd b hb).1
    apply trace_vanish hG (hH _ hz.1) ((hd b hb).2.2.2 hz.1.1)
    filter_upwards [hw.mem_nhds hb, hG.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hz.2), hG.continuousAt.preimage_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds hn)] with u hu' hk hn'
    exact Classical.byContradiction fun hne => hn' (hcg _
      ⟨interior_subset hk, (hgs i hu').1⟩ hne)
  have hz₁ : ∀ᵐ z ∂ν, z ∉ C → f z * nativeDiscPlaneTrace v g z = 0 :=
    hν.mono fun z h hn => by rw [hz z h hn, mul_zero]
  have hz₂ : ∀ᵐ z ∂ν, z ∉ C → g z * nativeDiscPlaneTrace v f z = 0 :=
    hν.mono fun z h hn => by
      rw [show g z = 0 from Classical.byContradiction fun h' => hn (hcg _ h.1 h'), zero_mul]
  have hf' : ∀ z ∈ C, ContDiffAt ℝ ∞ f z := fun z h => hF _ (hsub h).1
  have hg' : ∀ z ∈ C, ContDiffAt ℝ ∞ g z := fun z h => hH _ (hsub h).1
  have hi₁ := trace_supported hC hm (fun z h => ho z (hsub h).1) hf' hg' hz₁
  have hi₂ := trace_supported hC hm (fun z h => ho z (hsub h).1) hg' hf' hz₂
  refine ⟨hi₁, hi₂, ?_⟩
  let R := W a ∩ G a ⁻¹' interior K
  have he : ν.restrict (O a) = graph_volume (G a) R := by
    change μ.restrict (O a) = graph_volume (G a) (W a ∩ G a ⁻¹' K) at h₈
    unfold ν
    rw [Measure.restrict_comm h₁.measurableSet, h₈, graph_volume_restrict h₄ _
      isOpen_interior.measurableSet, inter_assoc, ← preimage_inter,
      inter_eq_self_of_subset_right interior_subset]
  have hr (b) (hb : b ∈ R) : G a b ∈ K ∩ S :=
    ⟨interior_subset hb.2, (hgs a hb.1).1⟩
  have hpc : IsCompact (P a '' C) := hC.image_of_continuousOn fun z h =>
    (h₆ _ (hCO h)).continuousAt.continuousWithinAt
  have hpr : P a '' C ⊆ R := by
    rintro _ ⟨z, hz', rfl⟩
    have hgz : z ∈ G a '' W a := by rw [h₃]; exact ⟨(hsub hz').1.2, hCO hz'⟩
    obtain ⟨b, hb, rfl⟩ := hgz
    rw [(h₇ b hb).2.1]
    exact ⟨hb, (hsub hz').2⟩
  have hpg (b) (hb : b ∈ R) (hne : g (G a b) ≠ 0) : b ∈ P a '' C :=
    ⟨_, hcg _ (hr _ hb) hne, (h₇ b hb.1).2.1⟩
  rw [integrate_chart h₄ h₁ he f _ hi₁ (hz₁.mono fun _ h hn => h (mt (@hCO _) hn)),
      integrate_chart h₄ h₁ he g _ hi₂ (hz₂.mono fun _ h hn => h (mt (@hCO _) hn))]
  exact (hQ.2 f g (fun b hb => (hF _ (hr b hb)).of_le (by simp))
    (fun b hb => (hH _ (hr b hb)).of_le (by simp)) ⟨_, hpc, hpr, hpg⟩).2.2

end DifferentialGeometry.PDE.RicciFlow
end
