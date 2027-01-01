/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsChildren
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # Countable determination of the glued maps over five children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

`limitRowAlongWholeTests_of_children` proves the frozen `LimitRowAlongWholeTestsStatement E`
(`LimitRowAlongWholeTests.lean`) from the five children of
`LimitRowAlongWholeTestsChildren.lean`. With an open exhaustion `V_m ⊆ K_m ⊆ ℛ*` of `ℛ*` by
compact `K_m` (`exists_open_exhaustion_of_isOpen`, `limitRowStarTopology`), the tests on a
pair `(U, ψ)` read only the map `ψ`, and are indexed by `j = ⟨i, r⟩` (`Nat.pair`):

* `i = 0`: `ψ` is injective (as a time-preserving map) and smooth, slice by slice and jointly
  in every regular chart, on `K_r`;
* `i = 1`, `r = ⟨m, n, e⟩`: the two-point kernel defect is `< 1/(e+1)` on the compact
  `L_{m,n} = {(x, y) ∈ K_m × K_m : t(y) + 1/(n+1) ≤ t(x)}`;
* `i = 2, 3, 4`: the tests of the joint metric, time-vector and joint density children.

(i) Glued maps `D` along `κ` pass them: `D.exhausts` and the per-stage fields for `i = 0`,
`kernel_pairs` for `i = 1`, and the children for `i ≥ 2` (the density limit of `D` being
`limitRowStarDensity` on `ℛ*` by the density child). (ii) Maps passing them eventually are
eventual glued maps along the whole sequence (`LimitRowGlueEventual`): every compact subset of
`ℛ*` lies in some `K_m`, and every compact subset of `{t(y) < t(x)}` of `ℛ* × ℛ*` in some
`L_{m,n}`; the slice metric field is the slice child. The threshold diagonal of
`limitRowGlueMapsCore_of_children` gives the gluing core along the whole sequence, and the
closed floors (`limitRowGlueRadiusFloorClosed`, `limitRowGlueDensityFloorClosed`), the locally
uniform density convergence (`limitRowGlueDensityTendsto`), `limitRowStarDim`,
`limitRowStar_subset_regularPart` and `limitRowStarDensity_density_eq` give the glued maps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Helpers -/

/-- The chart region over an open set of space-time is open. -/
private theorem lrwt_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

section Tests

variable {Y : ℝ} (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)

/-- The stage map `ψ` at index `n` is injective (as a time-preserving map) and smooth, slice
by slice and jointly in every regular chart, on `U`. -/
private def lrwtGood (n : ℕ) (ψ : R.flow.SpaceTime → (Z (φ n)).M)
    (U : Set R.flow.SpaceTime) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, (x.time : ℝ) = y.time → ψ x = ψ y → x = y) ∧
  (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => ψ (c.toSpaceTime (y, ⟨s, hs⟩)))
      {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ U}) ∧
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead ψ (Z (φ n)).p c c') (lrstChartRegion₀ c c' U)

variable {R Z φ} in
private theorem lrwtGood_mono {n : ℕ} {ψ : R.flow.SpaceTime → (Z (φ n)).M}
    {U U' : Set R.flow.SpaceTime} (h : lrwtGood R Z φ n ψ U) (hU : U' ⊆ U) :
    lrwtGood R Z φ n ψ U' :=
  ⟨fun x hx y hy => h.1 x (hU hx) y (hU hy),
    fun c s hs => (h.2.1 c s hs).mono fun _ hy => hU hy,
    fun c c' hc' => (h.2.2 c c' hc').mono fun _ hq => ⟨hq.1, hq.2.1, fun h' => hU (hq.2.2 h')⟩⟩

/-- The two-point kernel defect of the stage map `ψ` at index `n` is `< 1/(e+1)` on `L`. -/
private def lrwtKernelTest (L : Set (R.flow.SpaceTime × R.flow.SpaceTime)) (e n : ℕ)
    (ψ : R.flow.SpaceTime → (Z (φ n)).M) : Prop :=
  ∀ z ∈ L, |(Z (φ n)).K (ψ z.1) ((Z (φ n)).T + z.1.time) (ψ z.2)
      ((Z (φ n)).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < 1 / ((e : ℝ) + 1)

end Tests

/-- **The gluing core from eventual glued maps**, along any `κ`: the threshold diagonal of
`limitRowGlueMapsCore_of_children` for one given `G`. -/
private theorem lrwt_core_of_eventual [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hZ.2.1 κ) :
    Nonempty (LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ) := by
  obtain ⟨hwl, hsc⟩ := limitRowStarTopology Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨V, hVo, hVm, hVc, hVex⟩ :=
    exists_open_exhaustion_of_isOpen (isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat)
  choose Kc hKc hVK hKS using hVc
  have hN : ∀ m, ∃ N, ∀ k ≥ N, G.Good (V m) k := fun m =>
    (eventually_atTop.1 (G.eventually_good (hKc m) (hKS m))).imp fun _ hN k hk =>
      (hN k hk).mono (hVK m)
  choose N hN using hN
  set N' : ℕ → ℕ := fun m => (Finset.range m).sup N with hN'def
  set W : ℕ → Set R.flow.SpaceTime := fun m => if m = 0 then ∅ else V (m - 1) with hWdef
  have hWgood : ∀ m k, N' m ≤ k → G.Good (W m) k := by
    intro m k hk
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact G.good_empty k
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hN j k ((Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self j))).trans hk)
  have hWm : Monotone W := by
    intro m n h
    rcases m with _ | i
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · rcases n with _ | j
      · omega
      · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact hVm (by omega)
  have hWo : ∀ m, IsOpen (W m) := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact isOpen_empty
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hVo j
  have hWS : ∀ m, W m ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hVK j).trans (hKS j)
  set mk : ℕ → ℕ := fun k => Nat.findGreatest (fun m => N' m ≤ k) k with hmkdef
  have hmk : ∀ k, N' (mk k) ≤ k := fun k =>
    Nat.findGreatest_spec (P := fun m => N' m ≤ k) (Nat.zero_le k) (by simp [hN'def])
  have hmkm : Monotone mk := fun k l h => Nat.findGreatest_mono (fun _ hm => hm.trans h) h
  refine ⟨
    { domain := fun k => W (mk k)
      map := G.map
      domain_open := fun k => hWo (mk k)
      domain_mono := fun k l h => hWm (hmkm h)
      domain_subset := fun k => hWS (mk k)
      exhausts := fun K hK hKS' => ?_
      injOn := fun k => (hWgood (mk k) k (hmk k)).1
      slice_smooth := fun c k s hs => (hWgood (mk k) k (hmk k)).2.1 c s hs
      slice_metric := G.slice_metric
      joint_smooth := fun c k c' hc' => (hWgood (mk k) k (hmk k)).2.2 c c' hc'
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      density_joint := G.density_joint
      kernel_pairs := G.kernel_pairs }⟩
  obtain ⟨m₀, hm₀⟩ := hVex K hK hKS'
  refine eventually_atTop.2 ⟨max (m₀ + 1) (N' (m₀ + 1)), fun k hk => ?_⟩
  have h1 : m₀ + 1 ≤ mk k :=
    Nat.le_findGreatest (P := fun m => N' m ≤ k) (le_of_max_le_left hk) (le_of_max_le_right hk)
  refine hm₀.trans (le_trans ?_ (hWm h1))
  simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  exact subset_rfl

/-! ## The assembly -/

/-- **Countable determination of the glued maps over five children** (density limit, joint
metric, time vector, joint density, slice metric). See the module docstring. -/
theorem limitRowAlongWholeTests_of_children
    (hdens : LimitRowAlongWholeTestsDensityEqStatement.{u} E)
    (hjm : LimitRowAlongWholeTestsJointMetricStatement.{u} E)
    (htv : LimitRowAlongWholeTestsTimeVectorStatement.{u} E)
    (hdj : LimitRowAlongWholeTestsDensityJointStatement.{u} E)
    (hsl : LimitRowAlongWholeTestsSliceStatement.{u} E) :
    LimitRowAlongWholeTestsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo : IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) :=
    isOpen_limitRowStar hR hS hI hIn hcompat
  obtain ⟨hwl, hsc⟩ := limitRowStarTopology Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨V, -, -, hVc, hVex⟩ := exists_open_exhaustion_of_isOpen hSo
  choose Kc hKc hVK hKS using hVc
  have hcof : ∀ K : Set R.flow.SpaceTime, IsCompact K →
      K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ m, K ⊆ Kc m := fun K hK hKS' =>
    (hVex K hK hKS').imp fun m hm => hm.trans (hVK m)
  -- the compact sets of the kernel tests
  have htc : Continuous fun x : R.flow.SpaceTime => (x.time : ℝ) := R.flow.continuous_time
  let L : ℕ → ℕ → Set (R.flow.SpaceTime × R.flow.SpaceTime) := fun m n =>
    (Kc m ×ˢ Kc m) ∩ {z | (z.2.time : ℝ) + 1 / ((n : ℝ) + 1) ≤ z.1.time}
  have hLc : ∀ m n, IsCompact (L m n) := fun m n =>
    ((hKc m).prod (hKc m)).inter_right
      (isClosed_le ((htc.comp continuous_snd).add continuous_const) (htc.comp continuous_fst))
  have hLS : ∀ m n, ∀ z ∈ L m n, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time := by
    intro m n z hz
    have h2 : (z.2.time : ℝ) + 1 / ((n : ℝ) + 1) ≤ z.1.time := hz.2
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨hKS m hz.1.1, hKS m hz.1.2, by linarith⟩
  have hLcof : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
      (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
        z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
      ∃ m n, K ⊆ L m n := by
    intro K hK hKp
    obtain ⟨m, hm⟩ := hcof (Prod.fst '' K ∪ Prod.snd '' K)
      ((hK.image continuous_fst).union (hK.image continuous_snd)) (by
        rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        exacts [(hKp z hz).1, (hKp z hz).2.1])
    obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ (z.1.time : ℝ) - z.2.time := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact hz.elim⟩
      · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
          ((htc.comp continuous_fst).sub (htc.comp continuous_snd)).continuousOn
        exact ⟨_, sub_pos.2 (hKp z₀ hz₀).2.2, fun z hz => isMinOn_iff.1 hmin z hz⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, n, fun z hz => ⟨⟨hm (Or.inl ⟨z, hz, rfl⟩), hm (Or.inr ⟨z, hz, rfl⟩)⟩, ?_⟩⟩
    have := hδK z hz
    change (z.2.time : ℝ) + 1 / ((n : ℝ) + 1) ≤ z.1.time
    linarith
  -- the tests of the children
  obtain ⟨T2, hT2i, hT2ii⟩ := hjm Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨T3, hT3i, hT3ii⟩ := htv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨T4, hT4i, hT4ii⟩ := hdj Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  let Tst : ℕ → ℕ → ∀ k : ℕ, (R.flow.SpaceTime → (Z (φ k)).M) → Prop := fun i r k ψ =>
    match i with
    | 0 => lrwtGood R Z φ k ψ (Kc r)
    | 1 => lrwtKernelTest R Z φ (L r.unpair.1 r.unpair.2.unpair.1) r.unpair.2.unpair.2 k ψ
    | 2 => T2 r k ψ
    | 3 => T3 r k ψ
    | 4 => T4 r k ψ
    | _ + 5 => True
  refine ⟨fun j k x => Tst j.unpair.1 j.unpair.2 k x.2, ?_, ?_⟩
  · -- (i) glued maps along `κ` pass every test
    intro κ hκ D
    have hsm : LrwtSmooth Z φ R C M a hI hIn hcompat κ D.map := fun K hK hKS' => by
      filter_upwards [D.exhausts K hK hKS'] with k hk
      exact ⟨fun c s hs => (D.slice_smooth c k s hs).mono fun y hy => hk hy,
        fun c c' hc' => (D.joint_smooth c k c' hc').mono fun _ hq =>
          ⟨hq.1, hq.2.1, fun h' => hk (hq.2.2 h')⟩⟩
    have hdj' : LrwtDensityJoint Z φ R C M a hI hIn hcompat κ hZ.2.1 D.map := by
      intro c c' hc'
      refine (D.density_joint c c' hc').congr (lrwt_isOpen_region₀ c c' hSo)
        (fun k q _ => rfl) fun q hq => ?_
      have h1 : q.1 ∈ c.times := interior_subset hq.1
      simp only [lrstChartFun, h1, ↓reduceDIte]
      exact (hdens Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D _ (hq.2.2 h1)).symm
    have key : ∀ i r, ∀ᶠ k in atTop, Tst i r (κ k) (D.map k) := by
      intro i r
      rcases i with _ | _ | _ | _ | _ | i
      · filter_upwards [D.exhausts (Kc r) (hKc r) (hKS r)] with k hk
        exact ⟨fun x hx y hy => D.injOn k x (hk hx) y (hk hy),
          fun c s hs => (D.slice_smooth c k s hs).mono fun y hy => hk hy,
          fun c c' hc' => (D.joint_smooth c k c' hc').mono fun _ hq =>
            ⟨hq.1, hq.2.1, fun h' => hk (hq.2.2 h')⟩⟩
      · exact D.kernel_pairs (L r.unpair.1 r.unpair.2.unpair.1) (hLc _ _) (hLS _ _)
          (1 / ((r.unpair.2.unpair.2 : ℝ) + 1)) (by positivity)
      · exact hT2i κ hκ D.map hsm D.joint_metric r
      · exact hT3i κ hκ D.map hsm D.time_vector r
      · exact hT4i κ hκ D.map hsm hdj' r
      · exact Eventually.of_forall fun _ => trivial
    intro j
    exact key _ _
  · -- (ii) maps passing every test give glued maps along the whole sequence
    intro x hx
    let ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M := fun k => (x k).2
    have hall : ∀ i r, ∀ᶠ k in atTop, Tst i r k (ψ k) := fun i r =>
      (hx (Nat.pair i r)).mono fun k hk => by
        simp only [Nat.unpair_pair] at hk
        exact hk
    have hgood : ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∀ᶠ k in atTop, lrwtGood R Z φ k (ψ k) K := fun K hK hKS' => by
      obtain ⟨m, hm⟩ := hcof K hK hKS'
      exact (hall 0 m).mono fun k hk => lrwtGood_mono hk hm
    have hsm : LrwtSmooth Z φ R C M a hI hIn hcompat id ψ := fun K hK hKS' =>
      (hgood K hK hKS').mono fun k hk => ⟨hk.2.1, hk.2.2⟩
    have hjm' : LrwtJointMetric Z φ R C M a hI hIn hcompat id ψ :=
      hT2ii ψ hsm fun r => hall 2 r
    have hker : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
        (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
          z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
          |(Z (φ i)).K (ψ i z.1) ((Z (φ i)).T + z.1.time) (ψ i z.2)
              ((Z (φ i)).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε := by
      intro K hK hKp ε hε
      obtain ⟨m, n, hKL⟩ := hLcof K hK hKp
      obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
      refine (hall 1 (Nat.pair m (Nat.pair n e))).mono fun k hk z hz => ?_
      have hk' : lrwtKernelTest R Z φ (L (Nat.pair m (Nat.pair n e)).unpair.1
          (Nat.pair m (Nat.pair n e)).unpair.2.unpair.1)
          (Nat.pair m (Nat.pair n e)).unpair.2.unpair.2 k (ψ k) := hk
      simp only [Nat.unpair_pair] at hk'
      exact (hk' z (hKL hz)).trans he
    let G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hZ.2.1 id :=
      { map := ψ
        eventually_injOn := fun K hK hKS' => (hgood K hK hKS').mono fun _ hk => hk.1
        eventually_slice_smooth := fun K hK hKS' => (hgood K hK hKS').mono fun _ hk => hk.2.1
        eventually_joint_smooth := fun K hK hKS' => (hgood K hK hKS').mono fun _ hk => hk.2.2
        slice_metric := hsl Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat ψ hsm hjm'
        joint_metric := hjm'
        time_vector := hT3ii ψ hsm fun r => hall 3 r
        density_joint := hT4ii ψ hsm fun r => hall 4 r
        kernel_pairs := hker }
    obtain ⟨Gc⟩ := lrwt_core_of_eventual hlim hZ hlt hS G
    exact ⟨
      { domain := Gc.domain
        map := Gc.map
        densityLimit := limitRowStarDensity R hZ.2.1
        domain_open := Gc.domain_open
        domain_mono := Gc.domain_mono
        domain_subset := Gc.domain_subset
        exhausts := Gc.exhausts
        injOn := Gc.injOn
        star_subset_regular := limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat
        dim_eq := limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
        slice_smooth := Gc.slice_smooth
        slice_metric := Gc.slice_metric
        joint_smooth := Gc.joint_smooth
        joint_metric := Gc.joint_metric
        time_vector := Gc.time_vector
        radius_lower := limitRowGlueRadiusFloorClosed Y Z hlim φ R C hZ a M hlt hS hI hIn
          hcompat _ strictMono_id Gc
        density_lower := limitRowGlueDensityFloorClosed Y Z hlim φ R C hZ a M hlt hS hI hIn
          hcompat _ strictMono_id Gc
        density_tendsto := limitRowGlueDensityTendsto Y Z hlim φ R C hZ a M hlt hS hI hIn
          hcompat _ strictMono_id Gc
        density_joint := Gc.density_joint
        density_eq := fun c s hs hsw => limitRowStarDensity_density_eq R hZ.2.1 a c s hs hsw
        kernel_pairs := Gc.kernel_pairs }⟩

/-- **The whole-sequence principle over the five children** of the countable determination
(`limitRowSpacetimeWholeSequence_of_tests`). -/
theorem limitRowSpacetimeWholeSequence_of_wholeTestsChildren
    (hdens : LimitRowAlongWholeTestsDensityEqStatement.{u} E)
    (hjm : LimitRowAlongWholeTestsJointMetricStatement.{u} E)
    (htv : LimitRowAlongWholeTestsTimeVectorStatement.{u} E)
    (hdj : LimitRowAlongWholeTestsDensityJointStatement.{u} E)
    (hsl : LimitRowAlongWholeTestsSliceStatement.{u} E) :
    LimitRowSpacetimeWholeSequenceStatement.{u} E :=
  limitRowSpacetimeWholeSequence_of_tests
    (limitRowAlongWholeTests_of_children hdens hjm htv hdj hsl)

end RicciFlow.Bamler.Structure
