/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedCarrierTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedMarkedSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedObservable
import RicciFlow.Geometry.Manifold.RegularDomain.CompactSublevel

/-! # Uniform first-order heat error for the actual round tangent's model observables -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal ENNReal Topology
namespace BryantBlueprint
universe u
open SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3+1) := ⟨by simp⟩
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- All bounded norming tests on a negatively timed cylindrical slab have
uniform first-order heat error at a fixed regular tracked point. The two
slice markings may come from completely unrelated choices. -/
theorem regularChart_uniform_round_row_error (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (φ : V.flow.RegularChart) (p : φ.Carrier) {a b c d t₀ : ℝ}
    (hb : b ≤ 0) (hac : a < c) (hcd : c < d) (hdb : d < b) (hslab : Icc a b ⊆ φ.times)
    (ht₀ : t₀ ∈ Ioo a b) (θ₀ : RoundSliceMarking V t₀) {B : ℝ} (hB : 0 ≤ B)
    (P : RoundNormingProfiles B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (s T : ℝ) (hs : s ∈ Icc c d) (hT : T ∈ Icc c d),
      (hst : s < T) → ∀ (θ : RoundSliceMarking V s) {c₁ c₂ : ℝ}, c₁ ^ 2 + c₂ ^ 2 ≤ 1 →
      ∀ (m : ℝ) (ξ : RoundLink),
      let st : φ.times := ⟨s,hslab ⟨hac.le.trans hs.1,hs.2.trans hdb.le⟩⟩
      let Tt : φ.times := ⟨T,hslab ⟨hac.le.trans hT.1,hT.2.trans hdb.le⟩⟩
      let U := θ.observed P c₁ c₂ m ξ
      |(∫ z, U z ∂V.flow.kernel ⟨s,θ.mem⟩ ⟨T,φ.times_subset Tt.2⟩ hst.le (φ.slice Tt p)) -
        U (φ.slice st p)| ≤ E*(T-s) := by
  let : LocallyConnectedSpace φ.Carrier := ChartedSpace.locallyConnectedSpace (Euc φ.dim) _
  obtain ⟨χ,hχ,hχc,hcomp,hχ₁,hχ0⟩ := RicciFlow.Geometry.Manifold.exists_smooth_compact_cutoff
    (I := 𝓡 φ.dim) (isCompact_singleton (x := p)) isOpen_connectedComponent
    (singleton_subset_iff.mpr mem_connectedComponent)
  rw [nhdsSet_singleton] at hχ₁
  have hp : χ p = 1 := hχ₁.self_of_nhds
  obtain ⟨hF,_⟩ := regularChart_synchronous_cylinder_metric hq e φ hb hslab ht₀ θ₀.equiv θ₀.metric
  have hX := (contMDiff_coe_sphere (m := ∞) (E := Euc 4) (n := 3)).comp
    (contMDiff_fst.comp hF.contMDiff)
  have hz := contMDiff_snd.comp hF.contMDiff
  let R := Real.sqrt (-4*a)
  have hab := (hac.trans hcd).trans hdb
  have hg : LocallySmoothOn φ.metric (Icc a b) := φ.isRicciFlowOn.locallySmooth
    a (hslab ⟨le_rfl,hab.le⟩) b (hslab ⟨hab.le,le_rfl⟩) hab.le
  have hsub : Icc c d ⊆ Ioo a b := fun _ h => ⟨hac.trans_le h.1,h.2.trans_lt hdb⟩
  obtain ⟨L,hL,hbound⟩ := exists_uniform_roundPlacementTest_bound P hB φ.metric isOpen_Ioo
    (hg.mono Ioo_subset_Icc_self) isCompact_Icc hsub χ hχ hχc _ hX _ hz R
  obtain ⟨C,hC,hcut⟩ := exists_uniform_abs_laplacian_bound_of_compact_test φ.metric isCompact_Icc
    (uniqueDiffOn_Icc hcd) (hg.mono (hsub.trans Ioo_subset_Icc_self)) hχ hχc
  let M := R*(Real.pi/4)+2*B
  have hM : 0 ≤ M := by dsimp [M,R]; positivity
  refine ⟨L+M*C,add_nonneg hL (mul_nonneg hM hC),fun s T hs hT hst θ c₁ c₂ hc m ξ => ?_⟩
  dsimp only
  let st : φ.times := ⟨s,hslab (Ioo_subset_Icc_self (hsub hs))⟩
  let Tt : φ.times := ⟨T,hslab (Ioo_subset_Icc_self (hsub hT))⟩
  have hr : sliceRadius ⟨s,θ.neg⟩ ≤ R := Real.sqrt_le_sqrt (by linarith only [(hsub hs).1])
  have hc₁ : |c₁| ≤ 1 := by nlinarith only [sq_abs c₁,abs_nonneg c₁,sq_nonneg c₂,hc]
  have hc₂ : |c₂| ≤ 1 := by nlinarith only [sq_abs c₂,abs_nonneg c₂,sq_nonneg c₁,hc]
  have hcr : |c₁*sliceRadius ⟨s,θ.neg⟩| ≤ R := by
    rw [abs_mul,abs_of_pos (sliceRadius_pos _)]
    simpa only [one_mul] using mul_le_mul hc₁ hr (sliceRadius_pos _).le zero_le_one
  obtain ⟨A,ε,o,hA,hε,ho,hsign,hpose⟩ := regularChart_round_marking_transition
    hq e φ p hb hslab ht₀ (hsub hs) θ₀.equiv θ₀.metric θ.equiv θ.metric
  have hpose' := hbound (sliceRadius ⟨s,θ.neg⟩) c₁ c₂ m ξ (θ.equiv ∘ φ.slice st) hcr hc₂
  obtain ⟨hsm,hLf⟩ := hpose' (by
    refine ⟨A p,ε p,o p,?_,fun y hy => ?_⟩
    · rcases hsign p with h | h <;> rw [h] <;> norm_num
    · have hconst {Y : Type} {w : φ.Carrier → Y} (hw : IsLocallyConstant w) : w y = w p :=
        hw.apply_eq_of_isPreconnected isPreconnected_connectedComponent (hcomp hy)
          mem_connectedComponent
      simpa only [hconst hA,hconst hε,hconst ho,Function.comp_apply,st] using hpose y)
  let a' := (a+c)/2
  have hac' : a < a' ∧ a' < c := by dsimp [a']; constructor <;> linarith
  have hi : Ico a' T ⊆ φ.openTimes := by
    intro r hr'
    have hi' : r ∈ Ioo a b := ⟨hac'.1.trans_le hr'.1,hr'.2.trans (hsub hT).2⟩
    refine ⟨hslab (Ioo_subset_Icc_self hi'),mem_nhdsWithin_of_mem_nhds ?_⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds hi') (Ioo_subset_Icc_self.trans hslab)
  apply regularChart_abs_heat_sub_observable_le hV hI hl φ p Tt (hac'.2.trans_le hT.1) hi
    ⟨s,θ.mem⟩ ⟨hac'.2.trans_le hs.1,hst⟩ _ (θ.observed_lipschitz P hc m ξ).continuous.measurable
    (θ.observed_abs_le P hc m ξ hr) χ hχ hχc hχ0 hp L C hL hC hsm
  · exact fun r h => hLf r ⟨hs.1.trans h.1,h.2.le.trans hT.2⟩
  · exact fun r h => hcut r ⟨hs.1.trans h.1,h.2.le.trans hT.2⟩

end BryantBlueprint
