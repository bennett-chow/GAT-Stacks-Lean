/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartSliceExitSplit
import RicciFlow.Bamler.Structure.RiemannianLocalLipschitzContinuationProof
import RicciFlow.Bamler.Structure.LimitRowGlueNearPreimageLocalInverse

/-! # (X-2L) PROVED: the one-link exit step of a convergence chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4800–4804), citing
Bamler II (arXiv:2008.09298v2), Theorem 9.21(a), metric line.

(X-2L) `ConvergenceChartSliceExitLinkStatement` (J451, `ConvergenceChartSliceExitSplit.lean`) is
proved here.

* `exists_nhds_lipschitz_partialInverse` (generic): if `f` is a local diffeomorphism at `p ∈ V`
  (`V` open) with `g' ≤ L² f^* h` on `V`, then near `f p` there is a right inverse `G` of `f`
  with values in `V` and `d_{g'}(G w₁, G w₂) ≤ L d_h(w₁, w₂)` (the proof of
  `exists_nhds_lipschitz_localInverse` with a general constant and without the inverse function
  theorem).
* `convergenceChartSliceExitLink`: with `ψ = K.toCarrier k`, `κ(q) = (K.chart k)(ψ q, τ)`,
  `ι(x) = φ(x, s)` and `B = B_{g^∞_τ}(p, r₀)`, put `S = ι⁻¹(κ(B))` and `F = κ⁻¹ ∘ ι`. Near each
  point of `S`, `F = G ∘ χ` for the slice transition `χ` (`RegularChart.exists_sliceTransition`,
  locally distance-preserving) and the local inverse `G` above, so `F` is locally `c`-Lipschitz
  on `S`. The sublevel set `{x ∈ S | d(q, F x) < R}` with `ρ + R < r₀` lies in the closed set
  `ι⁻¹(κ(B̄(p, r₁)))`, `r₁ = ρ + R`, image of a compact set (closed in `Q`) in the Hausdorff
  space-time, and `B̄(p, r₁) ⊆ B`. J420's `riemannianLocalLipschitz_continuation_of_lt` then
  gives `b ∈ S` and `d(q, F b) ≤ c r < c D`.

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open DifferentialGeometry.PDE.RicciFlow.Perelman
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

section LocalInverse

variable {n m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Local `L`-Lipschitz right inverses.** If `f` is a local diffeomorphism at `p ∈ V`, `V`
open, with `g'(u, u) ≤ L² h(df u, df u)` on `V`, then there are a neighbourhood `N` of `f p` and
a right inverse `G` of `f` on `N` with values in `V` and
`d_{g'}(G w₁, G w₂) ≤ L d_h(w₁, w₂)` on `N`. -/
theorem exists_nhds_lipschitz_partialInverse (g' : SmoothRiemannianMetric (𝓡 n) X)
    (h : SmoothRiemannianMetric (𝓡 m) M) {f : X → M} {p : X}
    (hf : IsLocalDiffeomorphAt (𝓡 n) (𝓡 m) ∞ f p) {V : Set X} (hV : IsOpen V) (hp : p ∈ V)
    {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ V, ∀ u : TangentSpace (𝓡 n) y, g'.inner y u u ≤
      L ^ 2 * h.inner (f y) (mfderiv (𝓡 n) (𝓡 m) f y u) (mfderiv (𝓡 n) (𝓡 m) f y u)) :
    ∃ N ∈ 𝓝 (f p), ∃ G : M → X, (∀ w ∈ N, G w ∈ V ∧ f (G w) = w) ∧
      ∀ w₁ ∈ N, ∀ w₂ ∈ N, riemannianEDistOf (I := 𝓡 n) g' (G w₁) (G w₂) ≤
        ENNReal.ofReal L * riemannianEDistOf (I := 𝓡 m) h w₁ w₂ := by
  obtain ⟨Φ, hpΦ, hfΦ⟩ := hf
  have hpt : f p = Φ p := hfΦ hpΦ
  set Ω : Set M := Φ.target ∩ Φ.symm ⁻¹' V with hΩ
  have hΩo : IsOpen Ω :=
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hV
  have hwΩ : f p ∈ Ω := by
    rw [hpt]
    refine ⟨Φ.map_source hpΦ, ?_⟩
    change Φ.toPartialEquiv.symm (Φ.toPartialEquiv p) ∈ V
    rw [Φ.left_inv hpΦ]
    exact hp
  have hfG : ∀ w ∈ Ω, f (Φ.symm w) = w := by
    intro w hw
    have h1 : f (Φ.symm w) = Φ (Φ.symm w) := hfΦ (Φ.map_target hw.1)
    rw [h1]
    exact Φ.right_inv hw.1
  have hup : ∀ z ∈ Ω, ∀ v : TangentSpace (𝓡 m) z,
      g'.inner (Φ.symm z) (mfderiv (𝓡 m) (𝓡 n) Φ.symm z v)
        (mfderiv (𝓡 m) (𝓡 n) Φ.symm z v) ≤ L ^ 2 * h.inner z v v := by
    intro z hz v
    have hyV : Φ.symm z ∈ V := hz.2
    have hys : Φ.symm z ∈ Φ.source := Φ.map_target hz.1
    have hev : f =ᶠ[𝓝 (Φ.symm z)] Φ := by
      filter_upwards [Φ.open_source.mem_nhds hys] with q hq using hfΦ hq
    have hder : mfderiv (𝓡 n) (𝓡 m) f (Φ.symm z) =
        mfderiv (𝓡 n) (𝓡 m) Φ (Φ.symm z) := hev.mfderiv_eq
    have h1 := hb (Φ.symm z) hyV (mfderiv (𝓡 m) (𝓡 n) Φ.symm z v)
    have e1 : f (Φ.symm z) = z := hfG z hz
    have e2 : mfderiv (𝓡 n) (𝓡 m) f (Φ.symm z) (mfderiv (𝓡 m) (𝓡 n) Φ.symm z v) = v := by
      rw [hder]
      exact mfderiv_partialDiffeomorph_symm_right_inv Φ hz.1 v
    let Qf : M → EuclideanSpace ℝ (Fin m) → ℝ := fun q w => h.inner q w w
    have e3 : Qf (f (Φ.symm z))
        (mfderiv (𝓡 n) (𝓡 m) f (Φ.symm z) (mfderiv (𝓡 m) (𝓡 n) Φ.symm z v)) = Qf z v :=
      congr (congrArg Qf e1) e2
    calc _ ≤ _ := h1
      _ = L ^ 2 * Qf z v := congrArg (fun r => L ^ 2 * r) e3
  obtain ⟨r, hr, hsub⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      h (f p) (hΩo.mem_nhds hwΩ)
  have hNΩ : ∀ w ∈ interior (riemannianClosedBallOf h (f p) (r / 4)), w ∈ Ω := fun w hw =>
    hsub (riemannianClosedBallOf_mono h (f p) (by linarith) (interior_subset hw))
  refine ⟨interior (riemannianClosedBallOf h (f p) (r / 4)), isOpen_interior.mem_nhds
    (DifferentialGeometry.Geometry.Metric.mem_interior_riemannianClosedBallOf h (f p)
      (by positivity)), Φ.symm, fun w hw => ⟨(hNΩ w hw).2, hfG w (hNΩ w hw)⟩, ?_⟩
  intro w₁ hw₁ w₂ hw₂
  have hd₁ : riemannianEDistOf h (f p) w₁ ≤ ENNReal.ofReal (r / 4) :=
    (interior_subset hw₁ : w₁ ∈ riemannianClosedBallOf h (f p) (r / 4))
  have hd₂ : riemannianEDistOf h (f p) w₂ ≤ ENNReal.ofReal (r / 4) :=
    (interior_subset hw₂ : w₂ ∈ riemannianClosedBallOf h (f p) (r / 4))
  have hball : riemannianClosedBallOf h w₁ (3 * r / 4) ⊆ Ω := by
    intro q hq
    refine hsub ?_
    change riemannianEDistOf h (f p) q ≤ ENNReal.ofReal r
    calc riemannianEDistOf h (f p) q
        ≤ riemannianEDistOf h (f p) w₁ + riemannianEDistOf h w₁ q :=
          riemannianEDistOf_triangle h _ _ _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (3 * r / 4) := add_le_add hd₁ hq
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hlt : riemannianEDistOf h w₁ w₂ < ENNReal.ofReal (3 * r / 4) := by
    calc riemannianEDistOf h w₁ w₂
        ≤ riemannianEDistOf h w₁ (f p) + riemannianEDistOf h (f p) w₂ :=
          riemannianEDistOf_triangle h _ _ _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := by
          rw [riemannianEDistOf_comm h w₁ (f p)]
          exact add_le_add hd₁ hd₂
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ < ENNReal.ofReal (3 * r / 4) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hmain := KappaSolutions.edistOf_map_le_of_metric_upper_on_ball h g' Φ.symm w₁ w₂
    (R := 3 * r / 4) (L := L) (by positivity) hL (fun q hq => (hball hq).1)
    (fun z hz v => hup z (hball hz) v) hlt
  exact hmain

end LocalInverse

/-- **(X-2L) PROVED**: the one-link exit step. See the module docstring. -/
theorem convergenceChartSliceExitLink : ConvergenceChartSliceExitLinkStatement.{u} := by
  intro I P A C W hI hIn hcompat K k Q hQ hinj hdiff τ hs c hc0 hcmp r₀ p hp hroom φ hφ a b s
    hsτ q ρ D hqa hpq hab hr
  obtain ⟨φ', rfl⟩ := hφ
  subst hsτ
  -- the two slice embeddings and their basic properties
  set ι : φ'.Carrier → (P (some k)).flow.SpaceTime := fun x =>
    ((φ'.toRegularPartChart (x, s) : (P (some k)).flow.regularPart) :
      (P (some k)).flow.SpaceTime) with hιdef
  set κ : K.lim.Carrier → (P (some k)).flow.SpaceTime := fun x =>
    (K.chart k).toSpaceTime (K.toCarrier k x, ⟨s, hs.1⟩) with hκdef
  have hκinj : Injective κ := fun q₁ q₂ h =>
    hinj (congrArg Prod.fst ((K.chart k).injective_toSpaceTime h))
  -- the same maps into the Hausdorff regular part
  set ι' : φ'.Carrier → (P (some k)).flow.regularPart := fun x => φ'.toRegularPartChart (x, s)
    with hι'def
  set κ' : K.lim.Carrier → (P (some k)).flow.regularPart := fun x =>
    (K.chart k).toRegularPartChart (K.toCarrier k x, ⟨s, hs⟩) with hκ'def
  have hι'c : Continuous ι' :=
    φ'.toRegularPartChart.isOpenEmbedding.continuous.comp (Continuous.prodMk_left _)
  have hκ'c : Continuous κ' :=
    ((K.chart k).toRegularPartChart.isOpenEmbedding.continuous.comp
      (Continuous.prodMk_left _)).comp hdiff.contMDiff.continuous
  have hκκ' : ∀ x, κ x = (κ' x : (P (some k)).flow.SpaceTime) := fun _ => rfl
  -- the ball `B(p, r₀)`, the domain `S` and the map `F = κ⁻¹ ∘ ι`
  set B : Set K.lim.Carrier := {q' | riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) p q' <
    ENNReal.ofReal r₀} with hBdef
  have hBopen : IsOpen B :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ p)
      continuous_const
  have hBQ : B ⊆ Q := fun q' hq' => hroom q' hq'
  set S : Set φ'.Carrier := {x | ∃ q' ∈ B, ι x = κ q'} with hSdef
  have : Nonempty K.lim.Carrier := ⟨p⟩
  set F : φ'.Carrier → K.lim.Carrier := fun x => invFun κ (ι x) with hFdef
  have hF : ∀ x q', ι x = κ q' → F x = q' := by
    intro x q' h
    simp only [hFdef, h]
    exact leftInverse_invFun hκinj q'
  -- the parameters
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc0).ne'
  have hρtop : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hr)
  obtain ⟨r, har, hrD⟩ := exists_between hab
  have hcr : ENNReal.ofReal c * r < ENNReal.ofReal c * D :=
    (ENNReal.mul_lt_mul_iff_right hc' ENNReal.ofReal_ne_top).mpr hrD
  have hroomR : ENNReal.ofReal c * D ≤ ENNReal.ofReal r₀ - ρ :=
    ENNReal.le_sub_of_add_le_left hρtop hr
  obtain ⟨R, hcrR, hR⟩ := exists_between (hcr.trans_le hroomR)
  have hρR : ρ + R < ENNReal.ofReal r₀ := lt_tsub_iff_left.1 hR
  set r₁ : ℝ := (ρ + R).toReal with hr₁def
  have hr₁ : ENNReal.ofReal r₁ = ρ + R := ENNReal.ofReal_toReal hρR.ne_top
  set Cb := riemannianClosedBallOf (K.lim.metric s) p r₁ with hCbdef
  have hCbB : Cb ⊆ B := fun q' hq' =>
    ((show riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) p q' ≤ ENNReal.ofReal r₁
      from hq').trans_eq hr₁).trans_lt hρR
  have hCbc : IsCompact Cb := hQ.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) (hCbB.trans hBQ)
  have hCl : IsClosed (ι' ⁻¹' (κ' '' Cb)) := (hCbc.image hκ'c).isClosed.preimage hι'c
  -- the base point
  have hqB : q ∈ B := hpq.trans_lt ((le_self_add).trans_lt hρR)
  have haS : a ∈ S := ⟨q, hqB, hqa⟩
  have hFa : F a = q := hF a q hqa
  -- (X-2L-cl) the closure condition
  have hcl : ∀ x ∈ closure {y | y ∈ S ∧
      riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) (F a) (F y) < R}, x ∈ S := by
    intro x hx
    have hsub : {y | y ∈ S ∧
        riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) (F a) (F y) < R} ⊆
        ι' ⁻¹' (κ' '' Cb) := by
      rintro y ⟨⟨q', -, hy⟩, hyR⟩
      rw [hFa, hF y q' hy] at hyR
      refine ⟨q', ?_, Subtype.ext (hκκ' q' ▸ hy).symm⟩
      change riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) p q' ≤ ENNReal.ofReal r₁
      rw [hr₁]
      exact (riemannianEDistOf_triangle _ p q q').trans (add_le_add hpq hyR.le)
    obtain ⟨q', hq'Cb, hx'⟩ := closure_minimal hsub hCl hx
    exact ⟨q', hCbB hq'Cb, (congrArg Subtype.val hx').symm⟩
  -- (X-2L-loc) the local `c`-Lipschitz bound of `F` on `S`
  have hloc : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ ∀ y ∈ U, ∀ y' ∈ U,
      riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) (F y) (F y') ≤
        ENNReal.ofReal c * riemannianEDistOf (I := 𝓡 φ'.dim) (φ'.metric s) y y' := by
    rintro x₀ ⟨q₀, hq₀B, hx₀⟩
    obtain ⟨χ, U₁, hU₁, hx₀U₁, hχx₀, hχc, hχe, hχd⟩ :=
      RegularChart.exists_sliceTransition φ' (K.chart k) (φ'.openTimes_subset s.2) hs.1 hx₀
    obtain ⟨V₀, hV₀, hV₀d⟩ := hχd x₀ hx₀U₁
    obtain ⟨N, hN, G, hGN, hGd⟩ := exists_nhds_lipschitz_partialInverse (K.lim.metric s)
      ((K.chart k).metric s) (hdiff q₀) hBopen hq₀B hc0 (fun y hy u => hcmp y (hBQ hy) u)
    have hNχ : χ ⁻¹' N ∈ 𝓝 x₀ :=
      (hχc.continuousAt (hU₁.mem_nhds hx₀U₁)).preimage_mem_nhds (hχx₀ ▸ hN)
    have hmem : ∀ y ∈ V₀ ∩ U₁ ∩ χ ⁻¹' N, ι y = κ (G (χ y)) ∧ G (χ y) ∈ B := by
      intro y hy
      obtain ⟨hGB, hψG⟩ := hGN (χ y) hy.2
      refine ⟨?_, hGB⟩
      change φ'.toSpaceTime (y, _) = (K.chart k).toSpaceTime (K.toCarrier k (G (χ y)), _)
      rw [hψG]
      exact hχe y hy.1.2
    refine ⟨V₀ ∩ U₁ ∩ χ ⁻¹' N, inter_mem (inter_mem hV₀ (hU₁.mem_nhds hx₀U₁)) hNχ,
      fun y hy => ⟨G (χ y), (hmem y hy).2, (hmem y hy).1⟩, ?_⟩
    intro y hy y' hy'
    rw [hF y _ (hmem y hy).1, hF y' _ (hmem y' hy').1, ← hV₀d y hy.1.1 y' hy'.1.1]
    exact hGd _ hy.2 _ hy'.2
  -- the continuation along a short path (J420)
  obtain ⟨⟨q', -, hb⟩, hbd⟩ := riemannianLocalLipschitz_continuation_of_lt (φ'.metric s)
    (riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s))
    (fun x y w => riemannianEDistOf_triangle _ x y w) F S (ENNReal.ofReal c) R hloc haS hcl
    har hcrR
  refine ⟨q', ?_, hb⟩
  rw [hFa, hF b q' hb] at hbd
  calc riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) p q'
      ≤ riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) p q +
          riemannianEDistOf (I := 𝓡 K.lim.dim) (K.lim.metric s) q q' :=
        riemannianEDistOf_triangle _ p q q'
    _ ≤ ρ + ENNReal.ofReal c * r := add_le_add hpq hbd
    _ < ρ + ENNReal.ofReal c * D := ENNReal.add_lt_add_left hρtop hcr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **(X) PROVED**: `convergenceChartSliceExit_of_link` with (X-2L) proved. -/
theorem convergenceChartSliceExit : ConvergenceChartSliceExitStatement.{u} :=
  convergenceChartSliceExit_of_link convergenceChartSliceExitLink

/-- **B1-iii over (S-1), (ii-b)**: `nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink` with
(X-2L) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exitProved
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hB : RegularParabolicBallSliceDepthStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink hreb convergenceChartSliceExitLink hB

end RicciFlow.Bamler.Structure
