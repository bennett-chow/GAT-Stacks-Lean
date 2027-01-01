/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924

/-! # Lemma 15.16(g) for the radius of 15.45(b)', over one row-geometry child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_tdrrm` (g) (l.4752, proof
l.4830–4844), via Bamler II, Theorem 9.24 (`SYNConvParabNbhd`, proved here as `thm924`).

## Proof

1. `lem1516g_finite`: at every finite radius `r` with `r < R(x)` and every future height
   `T⁺ ≤ r²` below a later limit time, Theorem 9.24 applies to row points `x_k → x` (the
   radius property (a) puts `r_Rm(x_k) > r` for large `k`; the child
   `Lem1516gRowGeometryStatement` gives the row-side hypotheses).
2. `T*` is the supremum of the heights `T` with `ofReal T ≤ R(x)²`, `t(x) + T ≤ sup I_∞` and
   the centre `x` surviving on `[t(x), t(x) + T)`. The death clause of step 1 at the centre
   forces every finite-radius output below `T*` to be the full requested height, and every
   output above `T*` to be `T*` itself.
3. The normalized finite-radius neighbourhoods exhaust the extended one
   (`ExtendedOpenParabolic.lean`), which gives containment in `R*`, unscathedness, death and
   the vanishing of `K(x''; ·)`.

## Child

* `Lem1516gRowGeometryStatement E`: the row-side hypotheses of Theorem 9.24 for row points with
  curvature radius `> r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Open future windows as unions -/

/-- A set containing every `P°(x; D, -T⁻, T⁺)`, `0 < T⁺ < m`, contains `P°(x; D, -T⁻, m)`. -/
theorem lem1516g_openParabolicNbhd_subset_of_lt {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜) {D Tm m : ℝ} (hm : 0 < m) {U : Set 𝓜}
    (hU : ∀ Tp, 0 < Tp → Tp < m → 𝓢.openParabolicNbhd x D Tm Tp ⊆ U) :
    𝓢.openParabolicNbhd x D Tm m ⊆ U := by
  intro z hz
  obtain ⟨y, hy, t, ht, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hz.1
  have hzt : 𝓢.time z = t := hyz.time_eq
  have h2 : 𝓢.time z < 𝓢.time x + m := hz.2.2
  have hmax : max (𝓢.time z - 𝓢.time x) 0 < m := max_lt (by linarith) hm
  refine hU ((max (𝓢.time z - 𝓢.time x) 0 + m) / 2)
    (by linarith [le_max_right (𝓢.time z - 𝓢.time x) 0]) (by linarith) ?_
  have hle : 𝓢.time z - 𝓢.time x ≤ max (𝓢.time z - 𝓢.time x) 0 := le_max_left _ _
  exact ⟨𝓢.mem_parabolicNbhd.2 ⟨y, hy, t, ⟨ht.1, by linarith⟩, hyz⟩, hz.2.1, by linarith⟩

/-- Unscathedness for every `0 < T⁺ < m` gives unscathedness at `m`. -/
theorem lem1516g_isOpenUnscathed_of_lt {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜) {D Tm m : ℝ} (hm : 0 < m)
    (hU : ∀ Tp, 0 < Tp → Tp < m → 𝓢.IsOpenUnscathed x D Tm Tp) :
    𝓢.IsOpenUnscathed x D Tm m := by
  refine ⟨(hU (m / 2) (by linarith) (by linarith)).1, fun y hy t ht => ?_⟩
  have h2 : t < 𝓢.time x + m := ht.1.2
  have hmax : max (t - 𝓢.time x) 0 < m := max_lt (by linarith) hm
  have hle : t - 𝓢.time x ≤ max (t - 𝓢.time x) 0 := le_max_left _ _
  exact (hU ((max (t - 𝓢.time x) 0 + m) / 2)
    (by linarith [le_max_right (t - 𝓢.time x) 0]) (by linarith)).2 y hy
    ⟨⟨ht.1.1, by linarith⟩, ht.2⟩

/-! ## The child -/

variable (E) in
/-- **Child: the row-side hypotheses of Theorem 9.24** (Bamler III, proof of `Lem_tdrrm` (g),
l.4830–4844, feeding Bamler II Theorem 9.24). In the setting of `Thm1545bStatement'`, let row
points `x_k → x_∞` within the correspondence have row curvature radius `r_Rm(x_k) > r`
eventually, and let `0 < T⁺ ≤ r²` with `t(x_∞) + T⁺` below a limit time. Then there are `C`
and `c > 0` such that for large `k`: `x_k` is regular in `P_k`, `P°(x_k; r, -r², T⁺)` is
unscathed in the regular part of `P_k`, `|Rm| ≤ C` on it, and `|B(x_k, r)| ≥ c`.

*Why true.* `P_k` is the support pair of the conjugate heat kernel of the pole of a closed
Ricci flow `(M_k, g_{k,t})_{t ∈ D_k}`, restricted to the left-open interval `I_k ⊆ D_k`
(`realize`). Eventually `I_k ⊇ [s₁, s]` with `t(x_∞) + T⁺ < s ≤ top_k` and `t(x_k) + T⁺ < s`,
so every time of the window `(t(x_k) - r², t(x_k) + T⁺) ∩ I_k` is below `top_k`, where the
slice is all of `M_k` and the restricted flow is a smooth Ricci flow: the points are regular,
slice balls are relatively compact (`M_k` is compact) and the points of `B(x_k, r)` survive
along the flow (as in `isOpenUnscathed_ricciFlowHeatKernelSupportPast`). `r_Rm(x_k) > r`
gives `|Rm| ≤ r⁻²` on `B_{g_{t(x_k)}}(x_k, r) × [t(x_k) - r², t(x_k) + r²]`, which contains
the neighbourhood since `T⁺ ≤ r²` (so `C = r⁻²`). The uniform Nash floor at the row points
(`nashSupportRowUniformNashFloor`, using the bound on the pole times) with the curvature
bound gives `|B(x_k, r₀)| ≥ κ r₀ⁿ` at a small scale `r₀ ≤ r` (Bamler I, Theorem 6.1, as in
`NashSupportRow'.exists_rowRegularChart`), hence the volume bound. -/
def Lem1516gRowGeometryStatement [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ r Tp : ℝ, 0 < r → 0 < Tp → Tp ≤ r ^ 2 →
      (∃ s ∈ I none, ((X none).time : ℝ) + Tp < s) →
      (∀ᶠ k in atTop, ENNReal.ofReal r < (ρ k).radius (X (some k))) →
      ∃ Cc c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∃ h : X (some k) ∈ (P (some k)).flow.regularPart,
        (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          ).IsOpenUnscathed ⟨X (some k), h⟩ r (r ^ 2) Tp ∧
        (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
          ).RmBoundedOn ((regularSpacetime hS.ordConnected_times hIn
            hS.regularPartsCompatible' (some k)).openParabolicNbhd ⟨X (some k), h⟩ r (r ^ 2)
              Tp) Cc ∧
        ENNReal.ofReal c ≤ regularBallVolume hS.ordConnected_times hIn
          hS.regularPartsCompatible' (some k) (X (some k)) r

/-! ## Step 1: one finite radius -/

/-- **Theorem 9.24 at one finite radius `r < R(x)`**, over the row-geometry child. -/
theorem lem1516g_finite [NeZero (Module.finrank ℝ E)]
    (hgeo : Lem1516gRowGeometryStatement.{u} E)
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (X : ∀ o, (P o).flow.SpaceTime)
    (hXc : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (h : X none ∈ (P none).flow.regularPart) {r Tp : ℝ} (hr : 0 < r) (hTp : 0 < Tp)
    (hTpr : Tp ≤ r ^ 2) (hs : ∃ s ∈ I none, ((X none).time : ℝ) + Tp < s)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal r < (ρ k).radius (X (some k))) :
    ∃ T' ∈ Ioc (0 : ℝ) Tp,
      Subtype.val '' (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
          none).openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) T' ⊆
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
          none).IsOpenUnscathed ⟨X none, h⟩ r (r ^ 2) T' ∧
        (T' < Tp → (∃ s ∈ I none, ((X none).time : ℝ) + T' < s) →
          (∀ z ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
              none).openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) T',
            ((X none).time : ℝ) + T' ∉ (regularSpacetime hS.ordConnected_times hIn
              hS.regularPartsCompatible' none).survivalTimes z) ∧
          ∀ D' < r, ∀ xt : (P none).flow.SpaceTime, ((X none).time : ℝ) + T' < xt.time →
            (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
              none).SupTendstoZero ((regularSpacetime hS.ordConnected_times hIn
                hS.regularPartsCompatible' none).sliceBall ⟨X none, h⟩ D')
              (((X none).time : ℝ) + T')
              (fun z => (P none).flow.regularPartHeatKernel xt z.1)) := by
  obtain ⟨Cc, c, hc, hP⟩ := hgeo P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hXc r Tp hr hTp hTpr hs hrad
  have hext : extend (P := P) (X none) (fun n => X (some n)) = X := by
    funext o
    cases o <;> rfl
  have hconv : C.PointConvergesWithin
      (fun o => (extend (P := P) (X none) (fun n => X (some n)) o).time)
      (fun o => (extend (P := P) (X none) (fun n => X (some n)) o).point) W := by
    rw [hext]
    exact hXc
  obtain ⟨s, hsI, hslt⟩ := hs
  have htop : ∃ s ∈ I none, ((X none).time : ℝ) < s := ⟨s, hsI, by linarith⟩
  obtain ⟨-, h', T', hT', hsub, hU, -, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (X none) (fun n => X (some n)) hconv htop r (r ^ 2) Tp Cc c hr
    (by positivity) hTp hc hP
  exact ⟨T', hT', hsub, hU, fun hlt hg => ⟨(hab hlt hg).1, fun D' hD' xt hxt =>
    ((hab hlt hg).2 D' hD').1 xt hxt⟩⟩

/-! ## Steps 2 and 3: the common height and the extended neighbourhood -/

/-- **Lemma 15.16(g) for the radius of 15.45(b)'** (`Lem_tdrrm` (g), Bamler III l.4752), over
the row-geometry child. `T*` is the supremum of the heights below `R(x)²` and `sup I_∞` on
which the centre survives; the finite-radius outputs of Theorem 9.24 stabilize at `T*`. -/
theorem lem1516g_of_rowGeometry [NeZero (Module.finrank ℝ E)]
    (hgeo : Lem1516gRowGeometryStatement.{u} E) : Lem1516gStatement.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop hBdd R hR x _ hxlt hRpos h
  obtain ⟨X, hX0, hXc, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun n => hS.fullyDefined (some n))
    (fun n => (hIn (some n)).nonempty) hS.hConcentrated x
  subst hX0
  have hRX := hR X hxlt hXc
  have hne : (I none).Nonempty := ⟨_, (P none).subset (X none).time.2⟩
  have hxI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  let 𝓢 := regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none
  let t0 : ℝ := (X none).time
  let S : ℝ := sSup (I none)
  have hsS : ∀ s ∈ I none, s ≤ S := fun s hs => le_csSup hBdd hs
  have hmemI : ∀ s ∈ I none, ∀ t, t0 ≤ t → t ≤ s → t ∈ I none := fun s hs t h1 h2 =>
    (hS.ordConnected none).out hxI hs ⟨h1, h2⟩
  -- survival of the centre from unscathedness
  have hcentre : ∀ {r T : ℝ}, 0 < r → 𝓢.IsOpenUnscathed ⟨X none, h⟩ r (r ^ 2) T →
      ∀ t ∈ I none, t0 ≤ t → t < t0 + T → t ∈ 𝓢.survivalTimes ⟨X none, h⟩ :=
    fun {r T} hr hU t ht h1 h2 => hU.2 _ (𝓢.mem_sliceBall_self hr)
      ⟨⟨by change t0 - r ^ 2 < t; nlinarith, h2⟩, hS.fullyDefined none ht⟩
  -- the finite-radius outputs
  have hfin : ∀ {r Tp : ℝ}, 0 < r → ENNReal.ofReal r < R (X none) → 0 < Tp → Tp ≤ r ^ 2 →
      (∃ s ∈ I none, t0 + Tp < s) → _ := fun {r Tp} hr hrR hTp hTpr hs =>
    lem1516g_finite hgeo hS hIn hτ₀ ρ hTop X hXc h hr hTp hTpr hs
      (hRX.eventually (eventually_gt_nhds hrR))
  let G : Set ℝ := {T | 0 < T ∧ ENNReal.ofReal T ≤ R (X none) ^ 2 ∧ t0 + T ≤ S ∧
    ∀ t ∈ I none, t0 ≤ t → t < t0 + T → t ∈ 𝓢.survivalTimes ⟨X none, h⟩}
  have hofReal : ∀ {r T : ℝ}, 0 < r → ENNReal.ofReal r < R (X none) → T ≤ r ^ 2 →
      ENNReal.ofReal T ≤ R (X none) ^ 2 := fun {r T} hr hrR hT =>
    (ENNReal.ofReal_le_ofReal hT).trans
      ((ENNReal.ofReal_pow hr.le 2).trans_le (pow_le_pow_left' hrR.le 2))
  obtain ⟨r₀, _, hr₀, hr₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp hRpos
  have hr₀' : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀
  obtain ⟨s₀, hs₀, hts₀⟩ := hxlt
  have hGne : G.Nonempty := by
    have hp : 0 < min (r₀ ^ 2) ((s₀ - t0) / 2) :=
      lt_min (by positivity) (by change t0 < s₀ at hts₀; linarith)
    obtain ⟨T, hT, -, hU, -⟩ := hfin hr₀' hr₀R hp (min_le_left _ _)
      ⟨s₀, hs₀, by linarith [min_le_right (r₀ ^ 2) ((s₀ - t0) / 2)]⟩
    refine ⟨T, hT.1, hofReal hr₀' hr₀R (hT.2.trans (min_le_left _ _)), ?_,
      hcentre hr₀' hU⟩
    linarith [hT.2.trans (min_le_right _ _), hsS s₀ hs₀]
  have hGbdd : BddAbove G := ⟨S - t0, fun T hT => by linarith [hT.2.2.1]⟩
  set Tstar := sSup G with hTstar
  obtain ⟨T₀, hT₀⟩ := hGne
  have hTpos : 0 < Tstar := hT₀.1.trans_le (le_csSup hGbdd hT₀)
  have hTS : t0 + Tstar ≤ S := by
    have : Tstar ≤ S - t0 := csSup_le ⟨T₀, hT₀⟩ fun T hT => by linarith [hT.2.2.1]
    linarith
  have hTR : ENNReal.ofReal Tstar ≤ R (X none) ^ 2 := by
    by_cases htop : R (X none) ^ 2 = ⊤
    · rw [htop]; exact le_top
    · exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr (csSup_le ⟨T₀, hT₀⟩ fun T hT =>
        (ENNReal.ofReal_le_iff_le_toReal htop).mp hT.2.1)
  have hTsurv : ∀ t ∈ I none, t0 ≤ t → t < t0 + Tstar → t ∈ 𝓢.survivalTimes ⟨X none, h⟩ := by
    intro t ht h1 h2
    obtain ⟨T, hTG, hlt⟩ := exists_lt_of_lt_csSup ⟨T₀, hT₀⟩ (show t - t0 < Tstar by linarith)
    exact hTG.2.2.2 t ht h1 (by linarith)
  -- below `T*` every finite-radius output is the full height
  have hfull : ∀ {r Tp : ℝ}, 0 < r → ENNReal.ofReal r < R (X none) → 0 < Tp → Tp ≤ r ^ 2 →
      Tp < Tstar →
      Subtype.val '' 𝓢.openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) Tp ⊆
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        𝓢.IsOpenUnscathed ⟨X none, h⟩ r (r ^ 2) Tp := by
    intro r Tp hr hrR hTp hTpr hTpT
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hne (show t0 + Tp < S by linarith)
    obtain ⟨T', hT', hsub, hU, hd⟩ := hfin hr hrR hTp hTpr ⟨s, hs, hlt⟩
    rcases hT'.2.lt_or_eq with hT'lt | hT'eq
    · exfalso
      exact (hd hT'lt ⟨s, hs, by linarith⟩).1 ⟨X none, h⟩
        (RicciFlowSpacetime.mem_openParabolicNbhd_self hr (by positivity) hT'.1)
        (hTsurv _ (hmemI s hs _ (by linarith [hT'.1]) (by linarith)) (by linarith [hT'.1])
          (by linarith))
    · subst hT'eq
      exact ⟨hsub, hU⟩
  have hnorm : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R (X none) →
      Subtype.val '' 𝓢.openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) (min (r ^ 2) Tstar) ⊆
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        𝓢.IsOpenUnscathed ⟨X none, h⟩ r (r ^ 2) (min (r ^ 2) Tstar) := by
    intro r hr hrR
    have hm : 0 < min (r ^ 2) Tstar := lt_min (by positivity) hTpos
    refine ⟨?_, lem1516g_isOpenUnscathed_of_lt 𝓢 _ hm fun Tp hTp hlt =>
      (hfull hr hrR hTp (hlt.le.trans (min_le_left _ _))
        (hlt.trans_le (min_le_right _ _))).2⟩
    rintro _ ⟨z, hz, rfl⟩
    exact lem1516g_openParabolicNbhd_subset_of_lt 𝓢 _ hm
      (U := Subtype.val ⁻¹' smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible')
      (fun Tp hTp hlt w hw => (hfull hr hrR hTp (hlt.le.trans (min_le_left _ _))
        (hlt.trans_le (min_le_right _ _))).1 ⟨w, hw, rfl⟩) hz
  -- above `T*`, under the guard, the output is `T*` itself
  have hstab : ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < R (X none) → Tstar < r ^ 2 →
      ∀ s ∈ I none, t0 + Tstar < s →
      (∀ z ∈ 𝓢.openParabolicNbhd ⟨X none, h⟩ r (r ^ 2) Tstar,
          t0 + Tstar ∉ 𝓢.survivalTimes z) ∧
        ∀ D' < r, ∀ xt : (P none).flow.SpaceTime, t0 + Tstar < xt.time →
          𝓢.SupTendstoZero (𝓢.sliceBall ⟨X none, h⟩ D') (t0 + Tstar)
            (fun z => (P none).flow.regularPartHeatKernel xt z.1) := by
    intro r hr hrR hTr s hs hts
    set Tp := min (r ^ 2) ((Tstar + (s - t0)) / 2) with hTp
    have hTpT : Tstar < Tp := lt_min hTr (by linarith)
    have hTps : t0 + Tp < s := by linarith [min_le_right (r ^ 2) ((Tstar + (s - t0)) / 2)]
    obtain ⟨T', hT', -, hU, hd⟩ := hfin hr hrR (hTpos.trans hTpT) (min_le_left _ _)
      ⟨s, hs, hTps⟩
    have hT'eq : T' = Tstar := by
      rcases lt_trichotomy T' Tstar with hlt | heq | hgt
      · exfalso
        exact (hd (hlt.trans hTpT) ⟨s, hs, by linarith⟩).1 ⟨X none, h⟩
          (RicciFlowSpacetime.mem_openParabolicNbhd_self hr (by positivity) hT'.1)
          (hTsurv _ (hmemI s hs _ (by linarith [hT'.1]) (by linarith)) (by linarith [hT'.1])
            (by linarith))
      · exact heq
      · exfalso
        have hG : T' ∈ G := ⟨hT'.1, hofReal hr hrR (hT'.2.trans (min_le_left _ _)),
          by linarith [hT'.2, hsS s hs], hcentre hr hU⟩
        exact (not_le.2 hgt) (le_csSup hGbdd hG)
    subst hT'eq
    have hdd := hd hTpT ⟨s, hs, hts⟩
    exact ⟨hdd.1, hdd.2⟩
  refine ⟨Tstar, hTpos, hTR, ?_⟩
  intro 𝓢'
  refine ⟨?_, RicciFlowSpacetime.isExtendedOpenUnscathed_of_normalized 𝓢 ⟨X none, h⟩ hRpos
    hTpos hTR fun r hr hrR => (hnorm r hr hrR).2, fun hlt ⟨s, hs, hts⟩ => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact RicciFlowSpacetime.extendedOpenParabolicNbhd_subset_of_normalized 𝓢 ⟨X none, h⟩
      hRpos hTpos hTR
      (U := Subtype.val ⁻¹' smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible')
      (fun r hr hrR w hw => (hnorm r hr hrR).1 ⟨w, hw, rfl⟩) hz
  · exact RicciFlowSpacetime.not_survives_of_extendedOpenParabolicNbhd 𝓢 ⟨X none, h⟩ hRpos
      hTpos hlt fun r hr hrR hTr => (hstab hr hrR hTr s hs hts).1
  · intro x'' hx'' r' _ hr'R
    exact RicciFlowSpacetime.supTendstoZero_of_stabilized_radii 𝓢 ⟨X none, h⟩ hRpos hlt _
      (fun r hr hrR hTr D' hD' => (hstab hr hrR hTr s hs hts).2 D' hD' x'' hx'') hr'R

end RicciFlow.Bamler.Structure
