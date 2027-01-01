/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsAssembly

/-! # The slice fields of a reparametrization family

Proves `LimitRowGlueCenterFieldsSliceStatement E` (`LimitRowGlueCenterFields.lean`).

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps.

*Proof.* Both fields are local in the slice coordinate. Fix a chart `(c, c')`, a chart time `s`
(interior or not) and `z₀ ∈ c'.target` whose slice point `x₀ = c(c'⁻¹ z₀, s)` lies in `W_α`.

* The point `x₀ ∈ ℛ* ⊆ ℛ` lies in a regular chart `c₁` with `s` interior (`s < 0`,
  `R.times = Iic 0`). Read in the chart at `y₁ = c₁⁻¹ x₀`, the chart identity says that near
  `c₁'(y₁)`, for large `k`, `Θ^α_k(c₁(c₁'⁻¹ v, s)) = c₁(c₁'⁻¹ G₁_k v, s)` with
  `G₁_k = Θ^{α,c₁,c₁'}_k(s, ·)`, smooth and `C^∞`-convergent to the identity (a slice of the
  joint convergence, `MapCInfConvergenceOnCompacts.precomp`).
* The slice transitions `χ : c → c₁` and `χ' : c₁ → c` at time `s`
  (`RegularChart.exists_sliceTransition_isometry`) are smooth, and `χ' ∘ χ = id` near `y₀`.
  With `S = c₁' ∘ χ ∘ c'⁻¹` and `T = c' ∘ χ' ∘ c₁'⁻¹` the slice read of `Θ^α_k` through `(c, c')`
  is `T ∘ G₁_k ∘ S` near `z₀` for large `k`, which converges to `T ∘ S = id` by the chain rule
  (`MapCInfConvergenceOnCompacts.comp`).

Smoothness holds near each point for large `k`; finitely many neighbourhoods cover a compact set.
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

/-! ## Generic helpers -/

section Generic

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Convergence of a shifted sequence gives convergence of the sequence. -/
private theorem lrgcfs_unshift {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (N : ℕ) {U : Set F₁} {f : ℕ → F₁ → F₂}
    {g : F₁ → F₂} (h : MapCInfConvergenceOnCompacts U (fun k => f (k + N)) g) :
    MapCInfConvergenceOnCompacts U f g := by
  intro K hK hKU p ε hε
  obtain ⟨k0, hk0⟩ := h K hK hKU p ε hε
  refine ⟨k0 + N, fun k hk r hr x hx => ?_⟩
  have h1 : mapDerivNorm r (f (k - N + N)) g x ≤ ε := hk0 (k - N) (by omega) r hr x hx
  rwa [Nat.sub_add_cancel (by omega : N ≤ k)] at h1

/-- Convergence of a sequence gives convergence of its shifts. -/
private theorem lrgcfs_shift {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (N : ℕ) {U : Set F₁} {f : ℕ → F₁ → F₂}
    {g : F₁ → F₂} (h : MapCInfConvergenceOnCompacts U f g) :
    MapCInfConvergenceOnCompacts U (fun k => f (k + N)) g :=
  h.comp_subseq (φ := fun k => k + N) fun _ _ hab => Nat.add_lt_add_right hab N

/-- Order-`0` consequence of `C^∞` convergence on a compact set. -/
private theorem lrgcfs_norm_sub_le {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {G : ℕ → F₁ → F₂} {g : F₁ → F₂} {U : Set F₁}
    (h : MapCInfConvergenceOnCompacts U G g) {Q : Set F₁} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ q ∈ Q, ‖G k q - g q‖ ≤ ε := by
  obtain ⟨k0, hk0⟩ := h Q hQ hQU 0 ε hε
  refine eventually_atTop.2 ⟨k0, fun k hk q hq => ?_⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simpa only [mapDerivNorm, norm_iteratedFDeriv_zero] using h0

/-- **Transport of a convergence by a chart change.** If `G_k → id` in `C^∞` on `W₁`, eventually
smoothly, and `S`, `T` are smooth with `T ∘ S = id` on `W ∋ z₀` and `S(W) ⊆ V ∩ W₁`, then near
`z₀`, for large `k`, `G_k ∘ S` maps into `V` and `T ∘ G_k ∘ S` is smooth and converges to `id`. -/
private theorem lrgcfs_transport {S : E₁ → E₂} {T : E₂ → E₁} {W : Set E₁} {W₁ V : Set E₂}
    (hW : IsOpen W) (hW₁ : IsOpen W₁) (hV : IsOpen V) {z₀ : E₁} (hz₀ : z₀ ∈ W)
    (hSW : MapsTo S W (V ∩ W₁)) (hS : ContDiffOn ℝ ∞ S W) (hT : ContDiffOn ℝ ∞ T V)
    (hTS : ∀ w ∈ W, T (S w) = w) {G : ℕ → E₂ → E₂}
    (hG : MapCInfConvergenceOnCompacts W₁ G fun v => v)
    (hGs : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (G k) W₁) :
    ∃ W₀ : Set E₁, IsOpen W₀ ∧ z₀ ∈ W₀ ∧ W₀ ⊆ W ∧
      (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun w => T (G k (S w))) W₀ ∧
        MapsTo (fun w => G k (S w)) W₀ V) ∧
      MapCInfConvergenceOnCompacts W₀ (fun k w => T (G k (S w))) fun w => w := by
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW z₀ hz₀
  have hKW : Metric.closedBall z₀ (ρ / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρW
  have hKc : IsCompact (Metric.closedBall z₀ (ρ / 2)) := isCompact_closedBall z₀ _
  have hSK : IsCompact (S '' Metric.closedBall z₀ (ρ / 2)) :=
    hKc.image_of_continuousOn (hS.continuousOn.mono hKW)
  have hSKV : S '' Metric.closedBall z₀ (ρ / 2) ⊆ V ∩ W₁ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hSW (hKW hw)
  obtain ⟨δ, hδ, hδU⟩ := hSK.exists_cthickening_subset_open (hV.inter hW₁) hSKV
  have h0 := lrgcfs_norm_sub_le hG hSK (fun v hv => (hSKV hv).2) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.and hGs)
  have hW₀K : Metric.ball z₀ (ρ / 2) ⊆ Metric.closedBall z₀ (ρ / 2) :=
    Metric.ball_subset_closedBall
  have hW₀W : Metric.ball z₀ (ρ / 2) ⊆ W := hW₀K.trans hKW
  have hmapk : ∀ k, N ≤ k → MapsTo (fun w => G k (S w)) (Metric.ball z₀ (ρ / 2)) V := by
    intro k hk w hw
    have hv : S w ∈ S '' Metric.closedBall z₀ (ρ / 2) := ⟨w, hW₀K hw, rfl⟩
    refine (hδU (Metric.mem_cthickening_of_dist_le _ (S w) δ _ hv ?_)).1
    rw [dist_eq_norm]
    exact (hN k hk).1 _ hv
  have hSW₀ : ContDiffOn ℝ ∞ S (Metric.ball z₀ (ρ / 2)) := hS.mono hW₀W
  have hmap₁ : MapsTo S (Metric.ball z₀ (ρ / 2)) W₁ := fun w hw => (hSW (hW₀W hw)).2
  have hcd : ∀ k, N ≤ k → ContDiffOn ℝ ∞ (fun w => G k (S w)) (Metric.ball z₀ (ρ / 2)) :=
    fun k hk => (hN k hk).2.comp hSW₀ hmap₁
  refine ⟨Metric.ball z₀ (ρ / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    hW₀W, eventually_atTop.2 ⟨N, fun k hk => ⟨hT.comp (hcd k hk) (hmapk k hk), hmapk k hk⟩⟩, ?_⟩
  apply lrgcfs_unshift N
  have hB : MapCInfConvergenceOnCompacts (Metric.ball z₀ (ρ / 2))
      (fun k w => G (k + N) (S w)) S :=
    (lrgcfs_shift N hG).precomp Metric.isOpen_ball hW₁ hSW₀ hmap₁
      (fun n => (hN (n + N) (by omega)).2) contDiffOn_id
  have hC := hB.comp_of_finiteDimensional Metric.isOpen_ball hV
    (mapCInfConvergence_const (U := V) T) (fun k => hcd (k + N) (by omega)) hSW₀
    (fun _ => hT) hT (fun w hw => (hSW (hW₀W hw)).1) (fun k => hmapk (k + N) (by omega))
  exact hC.congr Metric.isOpen_ball (fun _ _ _ => rfl) fun w hw => (hTS w (hW₀W hw)).symm

end Generic

/-! ## Chart reads -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart region over an open set of space-time is open. -/
private theorem lrgcfs_isOpen_region (c : F.RegularChart)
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

/-- The slice read of a space-time self-map at a chart time. -/
private theorem lrgcfs_read_eq (Θ : F.SpaceTime → F.SpaceTime) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ c.times) (w : EuclideanSpace ℝ (Fin c.dim)) :
    lrgcRead Θ c c' (s, w) =
      c' (lrgcChartInv c (c'.symm w) (Θ (c.toSpaceTime (c'.symm w, ⟨s, hs⟩)))) := by
  simp only [lrgcRead, hs, ↓reduceDIte]

end ChartRead

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Local

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **The slice at an interior chart time.** Near `z₀`, for large `k`, the reparametrization
reads as `c(c'⁻¹ z, s) ↦ c(c'⁻¹ Θ^{α,c,c'}_k(s, z), s)`, with `Θ^{α,c,c'}_k(s, ·)` smooth, in the
chart target, and `C^∞`-convergent to the identity. -/
private theorem lrgcfs_interior (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hrp : LrgcfChartIdentity A Θ rp) (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) {s : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} (hz₀ : (s, z₀) ∈ lrstChartRegion₀ c c' (A.dom α)) :
    ∃ W : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen W ∧ z₀ ∈ W ∧
      ∃ G : ℕ → EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
      MapCInfConvergenceOnCompacts W G (fun w => w) ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (G k) W ∧ ∀ w ∈ W, G k w ∈ c'.target ∧
        ∀ h : s ∈ c.times, rp α k (c.toSpaceTime (c'.symm w, ⟨s, h⟩)) =
          c.toSpaceTime (c'.symm (G k w), ⟨s, h⟩) := by
  have hΩ := lrgcfs_isOpen_region c c' (A.dom_open α)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ (s, z₀) hz₀
  have hQΩ : Metric.closedBall (s, z₀) (r / 2) ⊆ lrstChartRegion₀ c c' (A.dom α) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrΩ
  have hQc : IsCompact (Metric.closedBall (s, z₀) (r / 2)) := isCompact_closedBall _ _
  have hT : Prod.snd '' Metric.closedBall (s, z₀) (r / 2) ⊆ c'.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hQΩ hq).2.1
  obtain ⟨δ, hδ, hδT⟩ :=
    (hQc.image continuous_snd).exists_cthickening_subset_open c'.open_target hT
  have hι : MapsTo (fun w : EuclideanSpace ℝ (Fin c.dim) => (s, w)) (Metric.ball z₀ (r / 2))
      (Metric.ball (s, z₀) (r / 2)) := by
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt (by linarith) hw
  have hιc : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin c.dim) => (s, w))
      (Metric.ball z₀ (r / 2)) := (contDiff_const.prodMk contDiff_id).contDiffOn
  have hsmooth : ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (Θ α c c' hc' k) (Metric.ball (s, z₀) (r / 2)) :=
    (hΘ.1 α c c' hc' _ hQΩ hQc).mono fun k hk q hq =>
      (hk q (Metric.ball_subset_closedBall hq)).contDiffWithinAt
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmooth
  refine ⟨Metric.ball z₀ (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    fun k w => Θ α c c' hc' k (s, w), ?_, ?_⟩
  · apply lrgcfs_unshift N
    have hB : MapCInfConvergenceOnCompacts (Metric.ball (s, z₀) (r / 2))
        (fun k => Θ α c c' hc' (k + N)) Prod.snd := fun K hK hKB =>
      lrgcfs_shift N (hΘ.2.1 α c c' hc') K hK
        (hKB.trans (Metric.ball_subset_closedBall.trans hQΩ))
    exact hB.precomp Metric.isOpen_ball Metric.isOpen_ball hιc hι
      (fun n => hN (n + N) (by omega)) contDiff_snd.contDiffOn
  · filter_upwards [hsmooth, lrgcfs_norm_sub_le (hΘ.2.1 α c c' hc') hQc hQΩ hδ,
      hrp α c c' hc' _ hQΩ hQc] with k hk1 hk2 hk3
    refine ⟨hk1.comp hιc hι, fun w hw => ⟨?_, fun h =>
      hk3 (s, w) (Metric.ball_subset_closedBall (hι hw)) h⟩⟩
    have hq := Metric.ball_subset_closedBall (hι hw)
    exact hδT (Metric.mem_cthickening_of_dist_le _ (s, w).2 δ _ ⟨_, hq, rfl⟩
      (by rw [dist_eq_norm]; exact hk2 _ hq))

/-- A point of `ℛ*` lies in a regular chart with its time interior to the chart times. -/
private theorem lrgcfs_chart (hR₀ : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∃ (c₁ : R.flow.RegularChart) (y₁ : c₁.Carrier) (h₁ : (x.time : ℝ) ∈ interior c₁.times),
      c₁.toSpaceTime (y₁, ⟨x.time, interior_subset h₁⟩) = x := by
  have hreg := limitRowStar_subset_regularPart hR₀ hS hI hIn hcompat hx
  obtain ⟨c, hct, ⟨⟨y, t⟩, hyt⟩⟩ := hreg
  obtain ⟨⟨-, htime⟩, -⟩ := hx
  have htx : (t : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hyt
  have hRn : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds htime) fun s hs => by rw [hR₀]; exact hs
  have hint : (x.time : ℝ) ∈ interior c.times := by
    rw [nhdsWithin_eq_nhds.2 hRn] at hct
    exact mem_interior_iff_mem_nhds.2 hct
  refine ⟨c, y, hint, ?_⟩
  have ht : t = ⟨x.time, interior_subset hint⟩ := Subtype.ext htx
  rw [← ht]
  exact hyt

/-- **The slice at any chart time.** Near `z₀`, for large `k`, the reparametrization reads as
`c(c'⁻¹ z, s) ↦ c(c'⁻¹ G_k z, s)` with `G_k` smooth, in the chart target, and `C^∞`-convergent
to the identity: `G_k = T ∘ Θ^{α,c₁,c₁'}_k(s, ·) ∘ S` through a chart `c₁` with `s` interior. -/
private theorem lrgcfs_local
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hrp : LrgcfChartIdentity A Θ rp) (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) {s : ℝ} (hs : s ∈ c.times)
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} (hz₀ : z₀ ∈ c'.target)
    (hx₀ : c.toSpaceTime (c'.symm z₀, ⟨s, hs⟩) ∈ A.dom α) :
    ∃ W : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen W ∧ z₀ ∈ W ∧
      ∃ G : ℕ → EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim),
      MapCInfConvergenceOnCompacts W G (fun w => w) ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (G k) W ∧ ∀ w ∈ W, G k w ∈ c'.target ∧
        rp α k (c.toSpaceTime (c'.symm w, ⟨s, hs⟩)) =
          c.toSpaceTime (c'.symm (G k w), ⟨s, hs⟩) := by
  obtain ⟨c₁, y₁, hs₁, hx⟩ := lrgcfs_chart hR hS (A.dom_subset α hx₀)
  change s ∈ interior c₁.times at hs₁
  have hs₁' : s ∈ c₁.times := interior_subset hs₁
  change c₁.toSpaceTime (y₁, ⟨s, hs₁'⟩) = c.toSpaceTime (c'.symm z₀, ⟨s, hs⟩) at hx
  obtain ⟨-, χ, U, hU, hy₀U, hχy, hχ, hχd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c c₁ hs hs₁' hx.symm
  obtain ⟨-, χ', U', hU', hy₁U', hχ'y, hχ', hχ'd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c₁ c hs₁' hs hx
  set c₁' := chartAt (EuclideanSpace ℝ (Fin c₁.dim)) y₁ with hc₁'def
  have hc₁' : c₁' ∈ atlas (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier := chart_mem_atlas _ y₁
  have hy₁s : y₁ ∈ c₁'.source := mem_chart_source _ y₁
  have hz₁ : (s, c₁' y₁) ∈ lrstChartRegion₀ c₁ c₁' (A.dom α) := by
    refine ⟨hs₁, c₁'.map_source hy₁s, fun h => ?_⟩
    have hl : c₁'.symm (c₁' y₁) = y₁ := c₁'.left_inv hy₁s
    simp only [hl]
    rw [hx]
    exact hx₀
  obtain ⟨W₁, hW₁, hz₁W₁, G₁, hG₁, hG₁ev⟩ := lrgcfs_interior A hΘ hrp α c₁ c₁' hc₁' hz₁
  -- the chart change maps
  set S : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₁.dim) :=
    fun w => c₁' (χ (c'.symm w)) with hSdef
  set T : EuclideanSpace ℝ (Fin c₁.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun v => c' (χ' (c₁'.symm v)) with hTdef
  set OS : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    c'.target ∩ c'.symm ⁻¹' (U ∩ χ ⁻¹' c₁'.source) with hOSdef
  set OT : Set (EuclideanSpace ℝ (Fin c₁.dim)) :=
    c₁'.target ∩ c₁'.symm ⁻¹' (U' ∩ χ' ⁻¹' c'.source) with hOTdef
  have hχc : ContMDiffOn (𝓡 c.dim) (𝓡 c₁.dim) ∞ χ U := hχd.contMDiffOn
  have hχ'c : ContMDiffOn (𝓡 c₁.dim) (𝓡 c.dim) ∞ χ' U' := hχ'd.contMDiffOn
  have hOS : IsOpen OS := c'.continuousOn_symm.isOpen_inter_preimage c'.open_target
    (hχc.continuousOn.isOpen_inter_preimage hU c₁'.open_source)
  have hOT : IsOpen OT := c₁'.continuousOn_symm.isOpen_inter_preimage c₁'.open_target
    (hχ'c.continuousOn.isOpen_inter_preimage hU' c'.open_source)
  have hSc : ContDiffOn ℝ ∞ S OS := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁')).comp
      (hχc.comp ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hc')).mono inter_subset_left) fun w hw => hw.2.1)
      fun w hw => hw.2.2
  have hTc : ContDiffOn ℝ ∞ T OT := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).comp
      (hχ'c.comp ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hc₁')).mono inter_subset_left) fun w hw => hw.2.1)
      fun w hw => hw.2.2
  set W := OS ∩ S ⁻¹' (OT ∩ W₁) with hWdef
  have hW : IsOpen W := hSc.continuousOn.isOpen_inter_preimage hOS (hOT.inter hW₁)
  have hy₀ : c'.symm z₀ ∈ c'.source := c'.map_target hz₀
  have hSz₀ : S z₀ = c₁' y₁ := by simp only [hSdef, hχy]
  have hz₀W : z₀ ∈ W := by
    refine ⟨⟨hz₀, hy₀U, ?_⟩, ?_, ?_⟩
    · rw [mem_preimage, hχy]
      exact hy₁s
    · rw [hSz₀]
      refine ⟨c₁'.map_source hy₁s, ?_, ?_⟩
      · rw [c₁'.left_inv hy₁s]
        exact hy₁U'
      · change χ' (c₁'.symm (c₁' y₁)) ∈ c'.source
        rw [c₁'.left_inv hy₁s, hχ'y]
        exact hy₀
    · rw [hSz₀]
      exact hz₁W₁
  have hTS : ∀ w ∈ W, T (S w) = w := by
    intro w hw
    have hl : c₁'.symm (S w) = χ (c'.symm w) := c₁'.left_inv hw.1.2.2
    have hU'w : χ (c'.symm w) ∈ U' := by
      have h := hw.2.1.2.1
      rwa [hl] at h
    have he : χ' (χ (c'.symm w)) = c'.symm w := by
      have h := (hχ' _ hU'w).symm.trans (hχ _ hw.1.2.1).symm
      exact congrArg Prod.fst (c.injective_toSpaceTime h)
    simp only [hTdef, hl, he]
    exact c'.right_inv hw.1.1
  obtain ⟨W₀, hW₀, hz₀W₀, hW₀W, hev, hconv⟩ := lrgcfs_transport hW hW₁ hOT hz₀W
    (fun w hw => hw.2) (hSc.mono inter_subset_left) hTc hTS hG₁ (hG₁ev.mono fun k hk => hk.1)
  refine ⟨W₀, hW₀, hz₀W₀, fun k w => T (G₁ k (S w)), hconv, ?_⟩
  filter_upwards [hev, hG₁ev] with k hk hk₁
  refine ⟨hk.1, fun w hw => ?_⟩
  have hwW := hW₀W hw
  have hu := hk.2 hw
  have hl : c₁'.symm (S w) = χ (c'.symm w) := c₁'.left_inv hwW.1.2.2
  obtain ⟨-, hrp₁⟩ := hk₁.2 (S w) hwW.2.2
  have hsrc : χ' (c₁'.symm (G₁ k (S w))) ∈ c'.source := hu.2.2
  refine ⟨c'.map_source hsrc, ?_⟩
  have e1 : c.toSpaceTime (c'.symm w, ⟨s, hs⟩) =
      c₁.toSpaceTime (c₁'.symm (S w), ⟨s, hs₁'⟩) := by
    rw [hl]
    exact hχ _ hwW.1.2.1
  have e2 : c₁.toSpaceTime (c₁'.symm (G₁ k (S w)), ⟨s, hs₁'⟩) =
      c.toSpaceTime (c'.symm (T (G₁ k (S w))), ⟨s, hs⟩) := by
    simp only [hTdef, c'.left_inv hsrc]
    exact hχ' _ hu.2.1
  rw [e1, hrp₁ hs₁', e2]

end Local

/-! ## The slice fields -/

/-- **The slice fields** (`LimitRowGlueCenterFieldsSliceStatement`): the slice reads of a
time-preserving family `Θ^α_k` with the chart identity are eventually smooth on compacta and
`C^∞`-convergent to the identity, through every regular chart and at every chart time. -/
theorem limitRowGlueCenterFieldsSlice : LimitRowGlueCenterFieldsSliceStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M _ hS hI hIn hcompat κ _ A Θ hΘ rp _ hrp _
  have hloc : ∀ (α : A.ι) (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ∀ z₀ ∈ c'.target, c.toSpaceTime (c'.symm z₀, ⟨s, hs⟩) ∈ A.dom α →
      ∃ W : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen W ∧ z₀ ∈ W ∧
        (∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun w => lrgcRead (rp α k) c c' (s, w)) W) ∧
        MapCInfConvergenceOnCompacts W (fun k w => lrgcRead (rp α k) c c' (s, w))
          fun w => w := by
    intro α c s hs c' hc' z₀ hz₀ hx₀
    obtain ⟨W, hW, hz₀W, G, hG, hev⟩ := lrgcfs_local hS A hΘ hrp α c c' hc' hs hz₀ hx₀
    have hread : ∀ᶠ k in atTop,
        EqOn (fun w => lrgcRead (rp α k) c c' (s, w)) (G k) W := by
      filter_upwards [hev] with k hk w hw
      obtain ⟨hT, hE⟩ := hk.2 w hw
      change lrgcRead (rp α k) c c' (s, w) = G k w
      rw [lrgcfs_read_eq (rp α k) c c' hs w, hE, lrgcChartInv_toSpaceTime, c'.right_inv hT]
    exact ⟨W, hW, hz₀W, (hev.and hread).mono fun k hk => hk.1.1.congr hk.2,
      hG.congr_eventually hW hread (eqOn_refl _ _)⟩
  refine ⟨?_, ?_⟩
  · intro α c s hs c' hc' Q hQ hQt hQd
    refine hQ.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ z ∈ S,
      ContDiffAt ℝ ∞ (fun w => lrgcRead (rp α k) c c' (s, w)) z) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ z hz => hz.elim
    · intro S T hST hT
      exact hT.mono fun k hk z hz => hk z (hST hz)
    · intro S T hS' hT
      exact (hS'.and hT).mono fun k hk z hz => hz.elim (hk.1 z) (hk.2 z)
    · intro z hz
      obtain ⟨W, hW, hzW, hsm, -⟩ := hloc α c s hs c' hc' z (hQt hz) (hQd z hz)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW),
        hsm.mono fun k hk y hy => hk.contDiffAt (hW.mem_nhds hy)⟩
  · intro α c s hs c' hc'
    refine MapCInfConvergenceOnCompacts.of_nhds fun z hz => ?_
    obtain ⟨W, hW, hzW, -, hconv⟩ := hloc α c s hs c' hc' z hz.1 hz.2
    exact ⟨W, hW.mem_nhds hzW, hconv⟩

end RicciFlow.Bamler.Structure
