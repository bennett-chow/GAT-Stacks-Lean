/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowIdentitySupport
import RicciFlow.Bamler.Structure.NashEntropyConvergence
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass

/-! # The rows child of `Thm_NN_in_limit` (a), repaired and proved on restricted rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 15.1 (l.4531–4539) with the
smooth definition of `subsec_NN_WW` (l.1838–1847).

**The defect.** `NashSupportRowLimitPointedNashStatement E` is not provable as stated: the
restricted branch of `NashSupportRow` allows a time set such as `[a, b] ∪ {c}`; at time `b` no
regular chart reaches the base time and the left side is `-n/2` (empty regular slice) or reads a
junk density. The repair adds `P.times.OrdConnected`, which the consumer has from
`Setting.ordConnected_times`.

* `NashSupportRowLimitPointedNashStatement' E`: the repaired child.
* `nashTransferEntropyConvergence_of_children'`: the frozen
  `NashTransferEntropyConvergenceStatement` over the repaired child and the intrinsic
  convergence child.
* `limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange`: for an `E`-modelled Ricci
  flow over an order-connected `D` with greatest time `T`, the support pair of the conjugate heat
  kernel at a pole at `T`, restricted to an order-connected `X ⊆ D`, has intrinsic `𝒩_z(τ)` equal
  to the smooth `𝒩_{z, 𝔱(z)}(τ)` whenever `𝔱(z) - τ ∈ X` has a time of `X` strictly below it.
  The chart is the identity chart of the flow read in `ℝ^{dim E}`, over `X ∩ (s₀, T)`.
* `NashSupportRow.limitPointedNash_eq_of_restrict` (restricted branch, **proved**) and
  `NashSupportRow.limitPointedNash_eq_of_whole` (whole branch with `I = D`, **proved**).
* `nashSupportRowLimitPointedNash'_of_children`: the repaired child over the single child
  `MetricFlowPairIndexInjectiveStatement`, which is only used in the whole branch: there the
  row data give `HEq P Q` for `P : MetricFlowPair I` and `Q : MetricFlowPair D`, from which
  `I = D` does not follow inside Lean.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.ModelChange
open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open _root_.Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
universe u uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child (rows), repaired.** `NashSupportRowLimitPointedNashStatement E` with the additional
hypothesis that the times of the pair form an interval: for a noncollapsed support row `ρ` of a
pair `P` with `P.times` order-connected, a point `z` and `τ > 0` such that `𝔱(z) - τ` is a time of
`P` with a time of `P` strictly below it, `𝒩_z(τ)` of `P.flow` is the smooth `𝒩_{z, 𝔱(z)}(τ)`. -/
def NashSupportRowLimitPointedNashStatement' : Prop :=
  ∀ (τ₀ Y₀ : ℝ) {I : Set ℝ} (P : MetricFlowPair.{u} I) (ρ : NashSupportRow.{u} E τ₀ Y₀ P),
    P.times.OrdConnected →
    ∀ (z : P.flow.SpaceTime) (τ : ℝ), 0 < τ → (z.time : ℝ) - τ ∈ P.times →
    (∃ s ∈ P.times, s < (z.time : ℝ) - τ) →
    limitPointedNash P.flow (Module.finrank ℝ E) z τ =
      pointedNashEntropy ρ.metric ρ.kernel ((z.time : ℝ) - τ) z.time (ρ.point z)

/-- **Child: the index of `MetricFlowPair` is determined by the type.** Used only for the whole
branch of `NashSupportRow`, whose `HEq` identifies terms of `MetricFlowPair I` and
`MetricFlowPair D`.

*Status.* True in the set-theoretic reading (for `I ≠ D` one of the two types contains a pair
whose time set is not contained in the other index, e.g. a one-point flow), but type
constructors are not injective in Lean's type theory, and no proof inside Lean is known. -/
def MetricFlowPairIndexInjectiveStatement : Prop :=
  ∀ I D : Set ℝ, MetricFlowPair.{u} I = MetricFlowPair.{u} D → I = D

variable {E}

/-- The support pair of the conjugate heat kernel at a pole `x₀` at the greatest time `T` of
the metric flow of a Ricci flow over `D` (the pair of `NashSupportRow.realize`). -/
abbrev poleSupportPair {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {D : Set ℝ}
    (hD : D.OrdConnected) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D)
    (hK : IsEvolvingHeatKernelOn g D K) {T : ℝ} (hT : IsGreatest D T) (x₀ : M) :
    MetricFlowPair.{u} D :=
  ofConjugateHeatFlowSupport ((metricFlowOfRicciFlowOn hD hflow hK).conjugateHeatKernelOfGreatest
    hT x₀)

/-- **`Thm_NN_in_limit` (a), closed over the repaired rows child and the intrinsic convergence
child.** As `nashTransferEntropyConvergence_of_children`, with `P.times` order-connected from
`Setting.ordConnected_times`. No subsequence is taken. -/
theorem nashTransferEntropyConvergence_of_children'
    (hrow : NashSupportRowLimitPointedNashStatement'.{u} E)
    (hint : NashTransferIntrinsicConvergenceStatement.{u} E) :
    NashTransferEntropyConvergenceStatement.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull
  refine (hint P C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull).congr' ?_
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r)] with k hk
  exact hrow τ₀ Y₀ (P (some k)) (ρ k) (hS.ordConnected_times (some k)) (X (some k)) (r ^ 2)
    (pow_pos hr 2) hk.1 hk.2

/-- The open time window `X ∩ (s₀, T)` of the identity chart, with its properties. -/
private theorem window_properties_pole {X : Set ℝ} (hXo : X.OrdConnected) {s₀ T : ℝ}
    (hs₀ : s₀ ∈ X) :
    (X ∩ Ioo s₀ T).OrdConnected ∧ (∀ r ∈ X ∩ Ioo s₀ T, ∃ s ∈ X ∩ Ioo s₀ T, s < r) ∧
      IsOpen (Subtype.val ⁻¹' (X ∩ Ioo s₀ T) : Set X) ∧
      ∀ t : (X ∩ Ioo s₀ T : Set ℝ), IsLeftAccumulationTime (X ∩ Ioo s₀ T) t := by
  have hc : (X ∩ Ioo s₀ T).OrdConnected := hXo.inter ordConnected_Ioo
  have hl : ∀ r ∈ X ∩ Ioo s₀ T, ∃ s ∈ X ∩ Ioo s₀ T, s < r := by
    intro r hr
    refine ⟨(s₀ + r) / 2, ⟨hXo.out hs₀ hr.1 ⟨by linarith [hr.2.1], by linarith [hr.2.1]⟩,
      by linarith [hr.2.1], by linarith [hr.2.1, hr.2.2]⟩, by linarith [hr.2.1]⟩
  refine ⟨hc, hl, ?_, fun t => ?_⟩
  · have he : (Subtype.val ⁻¹' (X ∩ Ioo s₀ T) : Set X) = Subtype.val ⁻¹' Ioo s₀ T := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · obtain ⟨s, hs, hst⟩ := hl t t.2
    exact MetricFlow.isLeftAccumulationTime_of_ordConnected hc t ⟨⟨s, hs⟩, hst⟩

section ModelChange

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {D X : Set ℝ}

attribute [local instance] borelOf

/-- **`E`-modelled pole support rows, restricted.** For the metric flow `F₀` of an `E`-modelled
Ricci flow `(M, g)` over an order-connected `D` with greatest time `T` and heat kernel `K`, the
support pair of the conjugate heat kernel at `x₀ ∈ M_T`, restricted to an order-connected
`X ⊆ D`, has intrinsic `𝒩_z(τ)` equal to the smooth `𝒩_{z, 𝔱(z)}(τ)`, whenever `𝔱(z) - τ ∈ X`
has a time of `X` strictly below it. -/
theorem limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange
    (hD : D.OrdConnected) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D)
    (hK : IsEvolvingHeatKernelOn g D K) {T : ℝ} (hT : IsGreatest D T) (x₀ : M) (hX : X ⊆ D)
    (hXo : X.OrdConnected)
    (z : ((poleSupportPair hD hflow hK hT x₀).flow.restrict hX).SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ X)
    (hbelow : ∃ s₀ ∈ X, s₀ < (z.time : ℝ) - τ) :
    limitPointedNash ((poleSupportPair hD hflow hK hT x₀).flow.restrict hX)
        (Module.finrank ℝ E) z τ =
      pointedNashEntropy g K ((z.time : ℝ) - τ) z.time z.point.val := by
  obtain ⟨s₀, hs₀, hs₀s⟩ := hbelow
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  have hzT : (z.time : ℝ) ≤ T := hT.2 (hX z.time.2)
  have hs₀T : s₀ < T := hs₀s.trans (hlt.trans_le hzT)
  obtain ⟨hJc, hJl, hopen, hleft⟩ := window_properties_pole hXo (T := T) hs₀
  have hJX : X ∩ Ioo s₀ T ⊆ X := inter_subset_left
  have hJD : X ∩ Ioo s₀ T ⊆ D := hJX.trans hX
  have hIcc : Icc s₀ T ⊆ D := hD.out (hX hs₀) hT.1
  have hJI : X ∩ Ioo s₀ T ⊆ Icc s₀ T := fun r hr => Ioo_subset_Icc_self hr.2
  have hsJ : (z.time : ℝ) - τ ∈ X ∩ Ioo s₀ T := ⟨hs, hs₀s, hlt.trans_le hzT⟩
  have hflowI := hflow.mono hIcc
  have hflowE := hflow.mono hJD
  have hKE := hK.mono hJD
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t))
      (X ∩ Ioo s₀ T) :=
    (isRicciFlowOn_modelChanged hs₀T hflowI).mono hJI
  have hKR : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (g t)) (X ∩ Ioo s₀ T)
      (K : KernelFunction (ModelChanged E M)) :=
    (isEvolvingHeatKernelOn_modelChanged (hK.mono hIcc) hflowI.metric_local_extension).mono hJI
  let c : ((metricFlowOfRicciFlowOn hD hflow hK).restrict hJD).RegularChart :=
    (regularChartOfRicciFlowOn hJc hJl hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry hJc hflowE hKE hflowR hKR)
  have hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.2.1 hsJ.2.2))
  have hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ) :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected hXo ⟨_, hs⟩ ⟨⟨s₀, hs₀⟩, hs₀s⟩
  have hfull : ∀ t : (X ∩ Ioo s₀ T : Set ℝ),
      ((((metricFlowOfRicciFlowOn hD hflow hK).conjugateHeatKernelOfGreatest hT x₀).probability
        ⟨t, hJD t.2⟩ :
      Measure ((metricFlowOfRicciFlowOn hD hflow hK).Slice ⟨t, hJD t.2⟩))).support = univ := by
    intro t
    have htT : (⟨t, hJD t.2⟩ : D) < ⟨T, hT.1⟩ := show (t : ℝ) < T from t.2.2.2
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨T, hT.1⟩ htT]
    unfold metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ htT
  have hKxy := hK _ _ hlt (hD.out (hX hs) (hX z.time.2))
  have hcont : Continuous fun p : M => K z.point.val z.time p ((z.time : ℝ) - τ) :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 < K z.point.val z.time p ((z.time : ℝ) - τ) := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl z.point.val p
  have hvol := sliceVolume_modelChanged g ((z.time : ℝ) - τ)
  have hdens : Measure.comap (c.slice ⟨_, hsJ⟩)
      ((metricFlowOfRicciFlowOn hD hflow hK).kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
        (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ)) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel hD hflow hK
      (show (⟨(z.time : ℝ) - τ, hX hs⟩ : D) ≤ ⟨z.time, hX z.time.2⟩ from hlt.le)
      z.point.val).trans ?_
    refine (ite_eq_right_iff.2 fun h => absurd h hlt.ne).trans ?_
    exact congrArg (fun m => m.withDensity
      fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ))) hvol.symm
  have h := limitPointedNash_restrictSupport_eq_of_regularChart _ hX hXo hJX hopen hleft
    hfull c (Module.finrank ℝ E) z hτ hs hacc hsJ hcn (fun y => ⟨y, rfl⟩)
    (inferInstanceAs (CompactSpace M)) hcont hpos hdens
  refine h.trans ?_
  rw [show pointedNashEntropy g K ((z.time : ℝ) - τ) z.time z.point.val =
      -(∫ p, K z.point.val z.time p ((z.time : ℝ) - τ) *
        Real.log (K z.point.val z.time p ((z.time : ℝ) - τ)) ∂sliceVolume g ((z.time : ℝ) - τ)) -
      (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (4 * Real.pi * ((z.time : ℝ) - ((z.time : ℝ) - τ))) -
      (Module.finrank ℝ E : ℝ) / 2 from rfl, sub_sub_cancel, ← hvol]
  rfl

end ModelChange

namespace NashSupportRow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {D : Set ℝ}

/-- **The restricted branch.** If `P` is the support pair of the conjugate heat kernel at the
pole, restricted to `I ⊆ D`, with `P.times = I ∩ D` order-connected, then the intrinsic and the
smooth entropies agree. -/
theorem limitPointedNash_eq_of_restrict (hD : D.OrdConnected)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D) (hK : IsEvolvingHeatKernelOn g D K)
    {T : ℝ} (hT : IsGreatest D T) (x₀ : M) {I : Set ℝ} (hID : I ⊆ D)
    (P : MetricFlowPair.{u} I)
    (hP : P = (poleSupportPair hD hflow hK hT x₀).restrict hID)
    (pt : P.flow.SpaceTime → M) (hpt : ∀ (z : P.flow.SpaceTime)
      (z' : ((poleSupportPair hD hflow hK hT x₀).restrict hID).flow.SpaceTime),
      HEq z z' → pt z = z'.point.val)
    (hPo : P.times.OrdConnected) (z : P.flow.SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ P.times) (hbelow : ∃ s ∈ P.times, s < (z.time : ℝ) - τ) :
    limitPointedNash P.flow (Module.finrank ℝ E) z τ =
      pointedNashEntropy g K ((z.time : ℝ) - τ) z.time (pt z) := by
  subst hP
  rw [hpt z z HEq.rfl]
  exact limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange hD hflow hK hT x₀
    inter_subset_right hPo z hτ hs hbelow

/-- **The whole branch, given `I = D`.** -/
theorem limitPointedNash_eq_of_whole (hD : D.OrdConnected)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D) (hK : IsEvolvingHeatKernelOn g D K)
    {T : ℝ} (hT : IsGreatest D T) (x₀ : M) {I : Set ℝ} (hID : I = D)
    (P : MetricFlowPair.{u} I)
    (hP : HEq P (poleSupportPair hD hflow hK hT x₀))
    (pt : P.flow.SpaceTime → M) (hpt : ∀ (z : P.flow.SpaceTime)
      (z' : (poleSupportPair hD hflow hK hT x₀).flow.SpaceTime),
      HEq z z' → pt z = z'.point.val)
    (hPo : P.times.OrdConnected) (z : P.flow.SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ P.times) (hbelow : ∃ s ∈ P.times, s < (z.time : ℝ) - τ) :
    limitPointedNash P.flow (Module.finrank ℝ E) z τ =
      pointedNashEntropy g K ((z.time : ℝ) - τ) z.time (pt z) := by
  subst hID
  obtain rfl := eq_of_heq hP
  rw [hpt z z HEq.rfl]
  exact limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange hD hflow hK hT x₀
    subset_rfl hPo z hτ hs hbelow

end NashSupportRow

/-- **The repaired rows child, closed over `MetricFlowPairIndexInjectiveStatement`**, which is
used only in the whole branch. The restricted branch is `NashSupportRow.limitPointedNash_eq_of_
restrict`, with no child. -/
theorem nashSupportRowLimitPointedNash'_of_children
    (hidx : MetricFlowPairIndexInjectiveStatement.{u}) :
    NashSupportRowLimitPointedNashStatement'.{u} E := by
  intro τ₀ Y₀ I P ρ hPo z τ hτ hs hbelow
  rcases ρ.realize with ⟨h1, h1'⟩ | ⟨h2, h2'⟩
  · exact NashSupportRow.limitPointedNash_eq_of_whole ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
      ρ.isGreatest ρ.pole (hidx _ _ (type_eq_of_heq h1)) P h1 ρ.point h1' hPo z hτ hs hbelow
  · exact NashSupportRow.limitPointedNash_eq_of_restrict ρ.ordConnected ρ.isRicciFlowOn
      ρ.isKernel ρ.isGreatest ρ.pole ρ.ambient_subset P h2 ρ.point h2' hPo z hτ hs hbelow

/-- **The restricted branch of `NashSupportRow.realize`**: `P` is the support pair of the pole
restricted to `I ⊆ D`, and `point` is the inclusion. -/
def NashSupportRow.IsRestrictBranch {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}
    (ρ : NashSupportRow.{u} E τ₀ Y₀ P) : Prop :=
  P = (poleSupportPair ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel ρ.isGreatest ρ.pole).restrict
      ρ.ambient_subset ∧
    ∀ (z : P.flow.SpaceTime) (z' : ((poleSupportPair ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
      ρ.isGreatest ρ.pole).restrict ρ.ambient_subset).flow.SpaceTime),
      HEq z z' → ρ.point z = z'.point.val

/-- **The repaired rows child on the restricted branch, proved** (no children). -/
theorem nashSupportRowLimitPointedNash'_of_isRestrictBranch (τ₀ Y₀ : ℝ) {I : Set ℝ}
    (P : MetricFlowPair.{u} I) (ρ : NashSupportRow.{u} E τ₀ Y₀ P) (hr : ρ.IsRestrictBranch)
    (hPo : P.times.OrdConnected) (z : P.flow.SpaceTime) (τ : ℝ) (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ P.times) (hbelow : ∃ s ∈ P.times, s < (z.time : ℝ) - τ) :
    limitPointedNash P.flow (Module.finrank ℝ E) z τ =
      pointedNashEntropy ρ.metric ρ.kernel ((z.time : ℝ) - τ) z.time (ρ.point z) :=
  NashSupportRow.limitPointedNash_eq_of_restrict ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
    ρ.isGreatest ρ.pole ρ.ambient_subset P hr.1 ρ.point hr.2 hPo z hτ hs hbelow

/-- **`Thm_NN_in_limit` (a) for restricted-branch rows, over the intrinsic convergence child
alone.** The frozen `NashTransferEntropyConvergenceStatement` with the additional hypothesis that
every row is on the restricted branch (`NashSupportRow.IsRestrictBranch`); the rows child is
`nashSupportRowLimitPointedNash'_of_isRestrictBranch`. No subsequence is taken. -/
theorem nashTransferEntropyConvergence_of_isRestrictBranch
    (hint : NashTransferIntrinsicConvergenceStatement.{u} E)
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)))
    (hρ : ∀ k, (ρ k).IsRestrictBranch)
    (X : ∀ o, (P o).flow.SpaceTime) (r : ℝ) (hr : 0 < r)
    (hbase : ((X none).time : ℝ) - r ^ 2 ∈ (P none).times)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ (X none).time
          (show ((X none).time : ℝ) - r ^ 2 ≤ (X none).time from sub_le_self _ (sq_nonneg r))
          (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0) :
    Tendsto (fun k => pointedNashEntropy (ρ k).metric (ρ k).kernel
        (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k))))
      atTop (𝓝 (limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2))) := by
  refine (hint P C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull).congr' ?_
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r)] with k hk
  exact nashSupportRowLimitPointedNash'_of_isRestrictBranch τ₀ Y₀ (P (some k)) (ρ k) (hρ k)
    (hS.ordConnected_times (some k)) (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2

end RicciFlow.Bamler.Structure
