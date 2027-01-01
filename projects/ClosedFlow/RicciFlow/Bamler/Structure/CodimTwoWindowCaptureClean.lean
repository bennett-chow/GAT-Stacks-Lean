/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleStatements
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-! # The capture of the slice chart points, import-clean

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5815–5816 (points `(x'_i, t'_i) → x'_∞`
within `𝒞`; `Lem_nu_Pstar_bound`); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30
and `Thm_smooth_convergence` (Theorem 9.31(c)).

`CodimTwoWindowCaptureStatementGen E n` has, word for word, the body of
`CodimTwoSliceWindowCaptureStatementGen E n` (`CodimTwoSliceReparamProof.lean`), restated here so
that the import closure avoids the `NoncollapsedRFLimit*` and Nash-transfer modules imported by
that file. It is proved (`codimTwoWindowCapture_of_children`) over

* Lane C's frozen `LimitRowRegularScaleSubconvergeStatement'` (subconvergence within `C` of
  row points with the floors `RegularScaleFloor'`; this carries `Lem_nu_Pstar_bound`), and
* the child `LimitRowWindowFloorCaptureStatement'`: one compact `Q ⊆ ℛ*_{-a}` such that every
  floor sequence converging within `C` lies eventually in `D.map` of `Q` (Definition 9.30 and
  Theorem 9.31(c)).

The floor conversion (`limitRow_regularScaleFloor'_of_floors`) turns the curvature-radius and
pole-kernel floors of `SliceConvergence` into `RegularScaleFloor'`: `K ≥ c` gives
`f = -log K - (n/2) log(4πa) ≤ -log c - (n/2) log(4πa)`. The uniform compact is the paper's
contradiction argument: chart points escaping `D.map(Q)` along a subsequence would have a
further subsequence converging within `C`, which the child captures. The preimages are then
unique by `D.injOn` (time `-a`, `Q ⊆ D.domain j` eventually by `D.exhausts`). Fixed-time
nullity of the singular set is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

variable (E) in
/-- **The capture** (restated body of `CodimTwoSliceWindowCaptureStatementGen E n`, Bamler III
l.5815–5816). See the module docstring. -/
def CodimTwoWindowCaptureStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∃ θ : ℕ → N → R.flow.SpaceTime, ∀ K : Set N, IsCompact K →
          ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
            K' ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
            (∀ z ∈ K', (z.time : ℝ) = -a) ∧
            ∀ᶠ j in atTop, ∀ x ∈ K, θ j x ∈ K' ∧ θ j x ∈ D.domain j ∧
              L'.chart j x = D.map j (θ j x)

variable (E) in
/-- **Child (Definition 9.30 and Theorem 9.31(c), uniformly).** Along an `𝔽`-limit of limit
rows, in the window situation (`Setting` for the tail `k ↦ k + M` on `(w, 0)`), for glued maps
`D` along `κ`, an age `a > 0` with `w < -a` and a floor `ρ > 0`, there is one compact
`Q ⊆ ℛ*_{-a}` (time `-a`) such that every sequence of row points of `φ ∘ κ ∘ κ'` with the floors
`r_Rm ≥ ρ`, `f ≤ ρ⁻¹` at age `a` that converges within `C` (along `κ ∘ κ'`, at the times `-a`)
lies eventually in `D.map_{κ' k}(Q)`.

Why true. A within-`C` limit `p` of such points is a smooth point (Definition 9.30: the floor
`r_Rm ≥ ρ` gives the unscathed parabolic ball with `|Rm| ≤ ρ⁻²`, and `f ≤ ρ⁻¹` with the
Gaussian kernel upper bound gives `|B(x_k, ρ)| ≥ c(Y, ρ) > 0`; for the subsequential limit use
`ℛ = ℛ*`, Bamler III `Cor_RRstar_RR`, as a fact behind this child, not a binder), so lies in
`ℛ*_{-a}`; the set of such limits is relatively compact in `ℛ_{-a}` (Lane C's
`LimitRowRegularScaleLimitCompactStatement'`), and its closure stays in `ℛ*` (the floors are
closed conditions). Take `Q` a compact neighbourhood of it in `ℛ*_{-a}`. By Theorem 9.31(c) the
points lie in `ψ_k(U_k)` with `ψ_k⁻¹(x_k) → p`, hence eventually in `ψ_k(Q)`. The glued maps
`D` are determined by their fields up to almost isometries preserving the metrics, the time
vector, the pole density and the two-point kernel, which preserve the floors; this is the
point at which an arbitrary `D` (not the Theorem 9.31 system itself) is handled.

Strictly smaller than `CodimTwoWindowCaptureStatementGen`: the subconvergence (the `P*`-bound
of `Lem_nu_Pstar_bound`), the slice charts and the floor conversion are removed. -/
def LimitRowWindowFloorCaptureStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < w) →
      Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ,
      ∀ a : ℝ, 0 < a → w < -a → ∀ ρ : ℝ, 0 < ρ →
        ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
          Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat ∧ (∀ z ∈ Q, (z.time : ℝ) = -a) ∧
          ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ x : ∀ k, (Z (φ (κ (κ' k)))).M,
            (∀ k, (Z (φ (κ (κ' k)))).RegularScaleFloor' a ρ (x k)) →
            ∀ p : R.flow.SpaceTime,
              LimitRowAlongPointsConverge C (fun k => κ (κ' k)) (fun _ => -a) x p →
              ∀ᶠ k in atTop, ∃ θ ∈ Q, x k = D.map (κ' k) θ

/-! ## The floor conversion -/

/-- **The slice floors give `RegularScaleFloor'`.** A curvature-radius floor `r` and a
pole-kernel floor `c` at the time `T - a` give the floors `r_Rm ≥ ρ`, `f ≤ ρ⁻¹` with
`ρ = min r (|B| + 1)⁻¹`, `B = -log c - (n/2) log(4πa)`. -/
theorem limitRow_regularScaleFloor'_of_floors {Y : ℝ} (Z : LimitRow.{u} E Y) {a r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) (x : Z.M)
    (h1 : ENNReal.ofReal r ≤ curvatureRadius Z.S x (Z.T + -a))
    (h2 : c ≤ Z.K Z.p Z.T x (Z.T + -a + 0)) :
    Z.RegularScaleFloor' a (min r (|-Real.log c - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * a)| + 1)⁻¹) x := by
  set B := -Real.log c - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a) with hB
  have hB1 : 0 < |B| + 1 := by positivity
  have hρ : 0 < min r (|B| + 1)⁻¹ := lt_min hr (inv_pos.mpr hB1)
  refine ⟨?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
    rwa [sub_eq_add_neg]
  · have h2' : c ≤ Z.K Z.p Z.T x (Z.T - a) := by
      rwa [add_zero, ← sub_eq_add_neg] at h2
    have hlog : Real.log c ≤ Real.log (Z.K Z.p Z.T x (Z.T - a)) := Real.log_le_log hc h2'
    have hinv : |B| + 1 ≤ (min r (|B| + 1)⁻¹)⁻¹ := by
      have := inv_anti₀ hρ (min_le_right r (|B| + 1)⁻¹)
      rwa [inv_inv] at this
    have hT : Z.T - (Z.T - a) = a := by ring
    unfold kernelPotential
    rw [hT]
    have hBle : B ≤ |B| := le_abs_self B
    linarith

/-! ## The capture over its children -/

/-- **The capture** over Lane C's subconvergence and the floor-capture child. -/
theorem codimTwoWindowCapture_of_children {n : ℕ}
    (hSub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hCap : LimitRowWindowFloorCaptureStatement'.{u} E) :
    CodimTwoWindowCaptureStatementGen.{u} E n := by
  intro _ _ Y X _ _ htol _ _ _ _ φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha N _ _ _ _ _ g
    L' D hwa
  have hZl : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have htolZ : Tendsto (fun i => ((X i).toLimitRow).tolerance) atTop (𝓝 0) := htol
  have ha0 : 0 < a := by linarith [ha.1]
  have hmain : ∀ K : Set N, IsCompact K → ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat ∧
      (∀ z ∈ Q, (z.time : ℝ) = -a) ∧
      ∀ᶠ j in atTop, Q ⊆ D.domain j ∧ ∀ x ∈ K, ∃ θ ∈ Q, L'.chart j x = D.map j θ := by
    intro K hK
    obtain ⟨r, hr, hrK⟩ := L'.radius_lower K hK
    obtain ⟨η, hη, c, hc, hcK⟩ := L'.density_lower K hK
    set ρ := min r (|-Real.log c - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * a)| + 1)⁻¹ with hρdef
    have hρ : 0 < ρ := lt_min hr (inv_pos.mpr (by positivity))
    obtain ⟨Q, hQc, hQs, hQt, hQcap⟩ := hCap Y (fun i => (X i).toLimitRow) htolZ φ R C hZl w M
      hlt hS hI hIn hcompat κ hκ D a ha0 hwa ρ hρ
    refine ⟨Q, hQc, hQs, hQt, (D.exhausts Q hQc hQs).and ?_⟩
    by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨κ', hκ'm, hκ'⟩ := Filter.extraction_of_frequently_atTop
      (hne.and_eventually (hrK.and hcK))
    have hbad : ∀ k, ∃ x ∈ K, ¬ ∃ θ ∈ Q, L'.chart (κ' k) x = D.map (κ' k) θ := by
      intro k
      by_contra h
      push Not at h
      exact (hκ' k).1 fun x hx => by
        obtain ⟨θ, hθ, he⟩ := h x hx
        exact ⟨θ, hθ, he⟩
    choose x hxK hxbad using hbad
    have hfloor : ∀ k, ((X (φ (κ (κ' k)))).toLimitRow).RegularScaleFloor' a ρ
        (L'.chart (κ' k) (x k)) := fun k =>
      limitRow_regularScaleFloor'_of_floors _ hr hc _ ((hκ' k).2.1 _ (hxK k))
        ((hκ' k).2.2 0 ⟨by linarith, hη.le⟩ _ (hxK k))
    obtain ⟨κ'', hκ''m, p, hp⟩ := hSub Y (fun i => (X i).toLimitRow) htolZ φ R C hZl a ha0 ρ hρ
      (fun k => κ (κ' k)) (hκ.comp hκ'm) (fun _ => a) tendsto_const_nhds
      (fun k => L'.chart (κ' k) (x k)) hfloor
    have hev := hQcap (fun k => κ' (κ'' k)) (hκ'm.comp hκ''m)
      (fun k => L'.chart (κ' (κ'' k)) (x (κ'' k))) (fun k => hfloor (κ'' k)) p hp
    obtain ⟨k, hk⟩ := hev.exists
    exact hxbad (κ'' k) hk
  classical
  by_cases hne : Nonempty R.flow.SpaceTime
  · let θ : ℕ → N → R.flow.SpaceTime := fun j x =>
      if h : ∃ θ, θ ∈ D.domain j ∧ (θ.time : ℝ) = -a ∧ D.map j θ = L'.chart j x then h.choose
      else hne.some
    refine ⟨θ, fun K hK => ?_⟩
    obtain ⟨Q, hQc, hQs, hQt, hev⟩ := hmain K hK
    refine ⟨Q, hQc, hQs, hQt, hev.mono fun j hj x hx => ?_⟩
    obtain ⟨θ', hθ'Q, hθ'⟩ := hj.2 x hx
    have hex : ∃ θ, θ ∈ D.domain j ∧ (θ.time : ℝ) = -a ∧ D.map j θ = L'.chart j x :=
      ⟨θ', hj.1 hθ'Q, hQt θ' hθ'Q, hθ'.symm⟩
    have hθ : θ j x = hex.choose := dite_eq_left hex
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    have heq : hex.choose = θ' :=
      D.injOn j _ h1 _ (hj.1 hθ'Q) (by rw [h2, hQt θ' hθ'Q]) (by rw [h3, hθ'])
    rw [hθ, heq]
    exact ⟨hθ'Q, hj.1 hθ'Q, hθ'⟩
  · have hN : IsEmpty N := ⟨fun x => by
      obtain ⟨Q, -, -, -, hev⟩ := hmain {x} isCompact_singleton
      obtain ⟨j, hj⟩ := hev.exists
      obtain ⟨θ, -, -⟩ := hj.2 x rfl
      exact hne ⟨θ⟩⟩
    refine ⟨fun _ x => (hN.false x).elim, fun K _ => ⟨∅, isCompact_empty, empty_subset _,
      fun _ h => h.elim, Filter.Eventually.of_forall fun _ x _ => (hN.false x).elim⟩⟩

end RicciFlow.Bamler.Structure
