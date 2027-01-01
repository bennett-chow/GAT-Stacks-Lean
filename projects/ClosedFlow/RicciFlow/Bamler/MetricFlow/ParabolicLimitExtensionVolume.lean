/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStage
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import RicciFlow.LinearAlgebra.BilinearIsometry
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Measure.LocalIsometryOn
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-!
# Theorem 9.24, lane B6: the volume floor from `R^∞`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6232–6273. Lane B6
(with B6a), the volume floor of the lead's Q3 route A (the related development review notes): the `volume` clause of
Definition 9.20 at the stage points over a point `z = X p` of `R^∞`, with a constant `α` that
depends only on `R^∞`, `z` and a radius `s`, so that it is fixed before the subsequence `σ`.

## Main results

- `ParabolicStage.le_liminf_regularBallVolume`: for B4ab's identification `X` of
  `claim9241_ab` (injective on `S = (-T⁻₁, T⁺₁) × B_{g′_0}(x′, D₁)`, onto `P°(x_∞; D₁, …)`,
  chartwise isometric), `p ∈ S` with `dim = St.dim` at `X p`, `B_{R^∞}(X p, 2s) ⊆ P°` and
  `2s ≤ ρ`: every real `α ≤ |B_{R^∞}(X p, s)|` satisfies
  `α ≤ liminf_k |B(ys k, ρ)|` at the stage points `ys` of `p` along any `St.sub ∘ μ`. This is the
  `liminf` hypothesis of W (`ParabolicStage.exists_rStar`, B6-2).

## Route (proof repairs are routes, not grounds)

The floor is taken from `R^∞`, not from the stage (B6-2's `exists_le_regularBallVolume` gives a
constant that depends on the stage, hence on σ); no Bishop–Gromov step is needed. On the open set
`U` of the slice `B_{g′_0}(x′, D₁)` where `X(σ, ·)` lands in the `St.dim`-dimensional part of the
slice manifold `R^∞_t`, `X(σ, ·)` is a partial diffeomorphism `Φ` and an isometry (the inverse
function theorem; `dim` at `X p` makes `U ∋ p₂`). Its inverse is `1`-Lipschitz on the slice ball
`B(X p, 3s/2)`, which lies in `Φ(U)` by `B(X p, 2s) ⊆ P°`. With `E = U ∩ Φ⁻¹ B(X p, s)`, a
slice-volume change of variables (each chart piece of `sliceVolume` is an isometric open piece of
the slice manifold; B8.M's identity, for `sliceVolume`) gives `|B_{R^∞}(X p, s)| ≤ |E|_{g′_σ}`. On
the stage side `E ⊆ B_{g′_0}(x′, D₁)`, relatively compact as `D₁ < r`, where `ι_k^* g^k → g′_σ`
(`metric_tendsto`): for `L > 1` and large `k`, `ι_k ∘ Φ⁻¹` is `√L`-Lipschitz on the slice ball,
weakened to `2`-Lipschitz using `L ≤ 4`, so `ι_k(E) ⊆ B_{g^k}(ι_k p₂, 2s)`, and `2s ≤ ρ` puts it
in `B_{g^k}(ι_k p₂, ρ)`, a chart piece of the stage slice ball, of volume at least
`L^{-n/2} |E|`. Letting `L → 1` gives the floor itself (review R-AIR30 A7).

## Labels

Every declaration is **P**. No D, no K.
-/
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-- The inverse of a partial diffeomorphism that is isometric on its source is isometric on its
target. -/
private theorem symm_inner_self_eq {m : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) M) (h : SmoothRiemannianMetric (𝓡 m) N)
    (Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) M N ∞)
    (hΦ : ∀ y ∈ Φ.source, ∀ v w : TangentSpace (𝓡 m) y, g.inner y v w =
      h.inner (Φ y) (mfderiv (𝓡 m) (𝓡 m) Φ y v) (mfderiv (𝓡 m) (𝓡 m) Φ y w))
    {x : N} (hx : x ∈ Φ.target) (v : TangentSpace (𝓡 m) x) :
    g.inner (Φ.symm x) (mfderiv (𝓡 m) (𝓡 m) Φ.symm x v) (mfderiv (𝓡 m) (𝓡 m) Φ.symm x v) =
      h.inner x v v := by
  have hF := Φ.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) (Φ.map_target' hx)
  have hInv := Φ.symm.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) hx
  have htarget : ∀ᶠ z in 𝓝 x, z ∈ Φ.target := Φ.open_target.mem_nhds hx
  have heq : (Φ : M → N) ∘ (Φ.symm : N → M) =ᶠ[𝓝 x] id := htarget.mono fun _ hz => Φ.right_inv' hz
  have hderiv : mfderiv (𝓡 m) (𝓡 m) Φ (Φ.symm x) (mfderiv (𝓡 m) (𝓡 m) Φ.symm x v) = v := by
    have hcomp := mfderiv_comp_apply x hF hInv v
    have hid := DFunLike.congr_fun (heq.mfderiv_eq : mfderiv (𝓡 m) (𝓡 m)
      ((Φ : M → N) ∘ (Φ.symm : N → M)) x = mfderiv (𝓡 m) (𝓡 m) (id : N → N) x) v
    rw [mfderiv_id] at hid
    exact hcomp.symm.trans hid
  have hb := hΦ (Φ.symm x) (Φ.map_target' hx) (mfderiv (𝓡 m) (𝓡 m) Φ.symm x v)
    (mfderiv (𝓡 m) (𝓡 m) Φ.symm x v)
  have hright : (Φ : M → N) (Φ.symm x) = x := Φ.right_inv' hx
  rw [hderiv, hright] at hb
  exact hb

section Slice

variable {I' : Set ℝ} {F : MetricFlow.{u} I'} (hI : I'.OrdConnected) (hIn : I'.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
  {t : ℝ}

/-- **The slice volume is at most the volume of the slice manifold** (journal Definition 9.2 and
Theorem 9.12(a)): for `S` in the `n`-dimensional part of `R_t`, `|S|_{g_t}` is at most the
Riemannian volume of `S` in `SliceManifold F t n`. Each chart piece `ψ(U × {t}) ⊆ S` of
`sliceVolume` is the image of `U` under the slice map of `ψ`, an isometric open embedding, and
disjoint pieces have disjoint images. -/
private theorem sliceVolume_le_volume_sliceManifold {n : ℕ}
    [SigmaCompactSpace (SliceManifold F t n)] {S : Set F.regularPart}
    (hS : S ⊆ range (SliceManifold.val : SliceManifold F t n → F.regularPart)) :
    (F.regularPartSpacetime hI hIn hcompat).sliceVolume t S ≤
      riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
        (SliceManifold.val ⁻¹' S) := by
  have := borelSpace_borelOf (SliceManifold F t n)
  set 𝓢 := F.regularPartSpacetime hI hIn hcompat
  have key : ∀ θ ∈ 𝓢.atlas, ∀ (ht : t ∈ θ.times) (U : Set θ.Carrier), IsOpen U →
      𝓢.chartSliceImage θ t U ⊆ S →
      MeasurableSet ((SliceManifold.val : SliceManifold F t n → F.regularPart) ⁻¹'
          𝓢.chartSliceImage θ t U) ∧
        riemannianVolumeMeasure (𝓡 θ.dim) θ.Carrier (θ.metric t) U =
          riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
            ((SliceManifold.val : SliceManifold F t n → F.regularPart) ⁻¹'
              𝓢.chartSliceImage θ t U) := by
    rintro _ ⟨ψ, rfl⟩ ht U hU hUS
    rcases U.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · have h0 : 𝓢.chartSliceImage ψ.toRegularPartChart t ∅ = ∅ :=
        eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h
      simp [h0]
    obtain ⟨w, hw⟩ := hS (hUS ⟨q, hq, ht, rfl⟩)
    have hn : ψ.dim = n := w.dim_eq_of_toSpaceTime_eq ψ ht.1 (congrArg Subtype.val hw).symm
    have hV : (SliceManifold.val : SliceManifold F t n → F.regularPart) ⁻¹'
        𝓢.chartSliceImage ψ.toRegularPartChart t U =
        ψ.toSliceManifold ht hn '' U := by
      ext w'
      constructor
      · rintro ⟨y, hy, _, he⟩
        exact ⟨y, hy, SliceManifold.ext he⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, ht, rfl⟩
    have := borelSpace_borelOf ψ.Carrier
    have := borelSpace_borelOf ψ.toRegularPartChart.Carrier
    rw [hV]
    exact ⟨((ψ.isOpenEmbedding_toSliceManifold ht hn).isOpenMap U hU).measurableSet,
      Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry _ _ _
        (ψ.isLocalDiffeomorph_toSliceManifold ht hn) (ψ.injective_toSliceManifold ht hn)
        (fun a v w => (ψ.inner_sliceMetric_toSliceManifold ht hn a v w).symm) hU.measurableSet⟩
  refine iSup_le fun k => iSup_le fun θ => iSup_le fun hθ => iSup_le fun htθ =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hUS => iSup_le fun hdisj => ?_
  have hk := fun j => key (θ j) (hθ j) (htθ j) (U j) (hU j) (hUS j)
  calc ∑ j, riemannianVolumeMeasure (𝓡 (θ j).dim) (θ j).Carrier ((θ j).metric t) (U j)
      = ∑ j, riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
          ((SliceManifold.val : SliceManifold F t n → F.regularPart) ⁻¹'
            𝓢.chartSliceImage (θ j) t (U j)) := Finset.sum_congr rfl fun j _ => (hk j).2
    _ = riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (SliceManifold.metric F t n)
          (⋃ j, (SliceManifold.val : SliceManifold F t n → F.regularPart) ⁻¹'
            𝓢.chartSliceImage (θ j) t (U j)) := by
        rw [measure_iUnion (fun j l hjl => (hdisj hjl).preimage _) fun j => (hk j).1,
          tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun j => preimage_mono (hUS j))

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] [T2Space N] (g : SmoothRiemannianMetric (𝓡 m) N)
  {c : N → F.SpaceTime} {U : Set N}

omit [T2Space N] in
/-- **A chartwise isometric injective map into a slice is a partial diffeomorphism into the slice
manifold**: near each point of `U`, `c` is the slice map of a regular chart `φ` of dimension `m`
at `t` after an isometric `C^∞` map `ι`. Then `c`, read in `SliceManifold F t m`, is smooth with
an isometric (hence invertible) differential, and injective, so it is a partial diffeomorphism
with source `U` (the inverse function theorem). -/
private theorem exists_partialDiffeomorph_sliceManifold (hU : IsOpen U) (hinj : InjOn c U)
    (hreg : ∀ y ∈ U, c y ∈ F.regularPart)
    (hchart : ∀ y ∈ U, ∃ φ : F.RegularChart, φ.dim = m ∧ ∃ W : Set N, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧
      ∃ ι : N → φ.Carrier, ContMDiffOn (𝓡 m) (𝓡 φ.dim) ∞ ι W ∧ ∃ hφ : t ∈ φ.times,
        ∀ y' ∈ W, c y' = φ.toSpaceTime (ι y', ⟨t, hφ⟩) ∧ ∀ e₁ e₂ : TangentSpace (𝓡 m) y',
          (φ.metric t).inner (ι y') (mfderiv (𝓡 m) (𝓡 φ.dim) ι y' e₁)
            (mfderiv (𝓡 m) (𝓡 φ.dim) ι y' e₂) = g.inner y' e₁ e₂)
    {y₀ : N} (hy₀ : y₀ ∈ U) :
    ∃ Φ : PartialDiffeomorph (𝓡 m) (𝓡 m) N (SliceManifold F t m) ∞, Φ.source = U ∧
      (∀ y ∈ U, ((Φ y : F.regularPart) : F.SpaceTime) = c y) ∧
      IsLocalDiffeomorphOn (𝓡 m) (𝓡 m) ∞ Φ U ∧
      ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 m) y, g.inner y v w = (SliceManifold.metric F t m).inner
        (Φ y) (mfderiv (𝓡 m) (𝓡 m) Φ y v) (mfderiv (𝓡 m) (𝓡 m) Φ y w) := by
  classical
  choose φ hdim W hWo hyW hWU ι hι hφ hc using hchart
  have hop : ∀ y (hy : y ∈ U), t ∈ (φ y hy).openTimes := fun y hy =>
    (φ y hy).mem_openTimes_of_isRegularPoint (ι y hy y, ⟨t, hφ y hy⟩)
      ((hc y hy y (hyW y hy)).1 ▸ hreg y hy)
  let f : N → SliceManifold F t m := fun y => if hy : y ∈ U then
    (φ y hy).toSliceManifold (hop y hy) (hdim y hy) (ι y hy y) else
    (φ y₀ hy₀).toSliceManifold (hop y₀ hy₀) (hdim y₀ hy₀) (ι y₀ hy₀ y₀)
  have hf : ∀ y ∈ U, ((f y : F.regularPart) : F.SpaceTime) = c y := fun y hy => by
    simp only [f, dite_eq_left hy, RegularChart.coe_toSliceManifold]
    exact (hc y hy y (hyW y hy)).1.symm
  -- near each point, `f` is a chart slice map after `ι`
  have hloc : ∀ y (hy : y ∈ U),
      f =ᶠ[𝓝 y] (φ y hy).toSliceManifold (hop y hy) (hdim y hy) ∘ ι y hy := fun y hy => by
    filter_upwards [(hWo y hy).mem_nhds (hyW y hy)] with y' hy'
    refine SliceManifold.ext (Subtype.ext ?_)
    rw [hf y' (hWU y hy hy')]
    exact (hc y hy y' hy').1
  have hd : ∀ y (hy : y ∈ U), ContMDiffAt (𝓡 m) (𝓡 m) ∞ f y ∧ HasMFDerivAt (𝓡 m) (𝓡 m) f y
      ((mfderiv (𝓡 (φ y hy).dim) (𝓡 m) ((φ y hy).toSliceManifold (hop y hy) (hdim y hy))
        (ι y hy y)).comp (mfderiv (𝓡 m) (𝓡 (φ y hy).dim) (ι y hy) y)) := fun y hy => by
    have hs := ((φ y hy).contMDiff_toSliceManifold (hop y hy) (hdim y hy)).contMDiffAt
      (x := ι y hy y)
    have hιy := (hι y hy).contMDiffAt ((hWo y hy).mem_nhds (hyW y hy))
    exact ⟨(hs.comp y hιy).congr_of_eventuallyEq (hloc y hy),
      ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        (hιy.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq_abuse (hloc y hy)⟩
  have hmet : ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 m) y, g.inner y v w =
      (SliceManifold.metric F t m).inner (f y) (mfderiv (𝓡 m) (𝓡 m) f y v)
        (mfderiv (𝓡 m) (𝓡 m) f y w) := fun y hy v w => by
    have hdv : ∀ e, mfderiv (𝓡 m) (𝓡 m) f y e = mfderiv (𝓡 (φ y hy).dim) (𝓡 m)
        ((φ y hy).toSliceManifold (hop y hy) (hdim y hy)) (ι y hy y)
        (mfderiv (𝓡 m) (𝓡 (φ y hy).dim) (ι y hy) y e) := fun e => by
      rw [(hd y hy).2.mfderiv]
      rfl
    rw [hdv v, hdv w, ← (hc y hy y (hyW y hy)).2 v w, ← (φ y hy).inner_sliceMetric_toSliceManifold
      (hop y hy) (hdim y hy)]
    exact congrArg (fun q : SliceManifold F t m => (SliceManifold.metric F t m).inner q
      (mfderiv (𝓡 (φ y hy).dim) (𝓡 m) ((φ y hy).toSliceManifold (hop y hy) (hdim y hy))
        (ι y hy y) (mfderiv (𝓡 m) (𝓡 (φ y hy).dim) (ι y hy) y v))
      (mfderiv (𝓡 (φ y hy).dim) (𝓡 m) ((φ y hy).toSliceManifold (hop y hy) (hdim y hy))
        (ι y hy y) (mfderiv (𝓡 m) (𝓡 (φ y hy).dim) (ι y hy) y w)))
      (show f y = _ from dite_eq_left hy).symm
  have hdiff : IsLocalDiffeomorphOn (𝓡 m) (𝓡 m) ∞ f U :=
    ContMDiffOn.isLocalDiffeomorphOn_of_isInvertible_mfderiv
      (fun y hy => (hd y hy).1.contMDiffWithinAt) hU (by simp) fun y hy =>
      isInvertible_of_injective_of_finrank_eq rfl
        ((injective_iff_map_eq_zero (mfderiv (𝓡 m) (𝓡 m) f y)).2 fun e he => by
          by_contra h0
          have h1 := hmet y hy e e
          rw [he] at h1
          simp only [map_zero] at h1
          exact (g.pos y e h0).ne' h1)
  have hinj' : InjOn f U := fun y hy y' hy' he => hinj hy hy' ((hf y hy).symm.trans
    ((congrArg (fun z : SliceManifold F t m => ((z : F.regularPart) : F.SpaceTime)) he).trans
      (hf y' hy')))
  have : Nonempty N := ⟨y₀⟩
  exact ⟨partialDiffeomorphOfInjOnOpen f hU hdiff hinj', rfl, hf, hdiff, hmet⟩

end Slice

section Stage

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

attribute [-instance] Subtype.instMeasurableSpace in
/-- **B6, the volume floor** (Bamler 2023, Theorem 9.24's proof, TeX l.6232–6273; lane B6, the
lead's Q3 route A, the related development review notes). Let `X` be B4ab's identification on
`S = (-T⁻₁, T⁺₁) × B_{g′_0}(x′, D₁)` of a stage `St` with `D₁ < r` and window `[a, b]` around
`[-T⁻₁, T⁺₁]` (the injectivity, image and chartwise isometry clauses of `claim9241_ab`), and
`p ∈ S` with every regular chart through `X p` of dimension `St.dim` (B6-1's
`ParabolicStage.dim_eq_of_pointConvergesWithin`). If `B_{R^∞}(X p, 2s) ⊆ P°(x_∞; D₁, …)` and
`2s ≤ ρ`, then along every `St.sub ∘ μ` the stage points `ys` of `p` satisfy the `volume`
clause with the floor `|B_{R^∞}(X p, s)|`: `α ≤ |B_{R^∞}(X p, s)|` implies
`α ≤ liminf_k |B(ys k, ρ)|`. The floor comes from `R^∞` (no Bishop–Gromov) and depends only on
`R^∞`, `X p` and `s`, so it is fixed before σ. Label P. -/
theorem ParabolicStage.le_liminf_regularBallVolume
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hx : xInf ∈ (P none).flow.regularPart) {D₁ T₁m T₁p : ℝ}
    {X : ℝ × St.domain → (P none).flow.SpaceTime}
    (hinj : InjOn X (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁))
    (himage : X '' (Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁) =
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩
        D₁ T₁m T₁p)
    (hiso : ∀ p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁,
        ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧ p.2 ∈ W ∧
          W ⊆ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁ ∧ ∃ δ : ℝ, 0 < δ ∧
          Ioo (p.1 - δ) (p.1 + δ) ⊆ Ioo (-T₁m) T₁p ∧
          ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
            ∀ σ ∈ Ioo (p.1 - δ) (p.1 + δ), ∃ hσ : (xInf.time : ℝ) + σ ∈ φ.times, ∀ y ∈ W,
              X (σ, y) = φ.toSpaceTime (χ y, ⟨_, hσ⟩) ∧
              ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
                (φ.metric ((xInf.time : ℝ) + σ)).inner (χ y)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₁)
                  (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂)
    {p : ℝ × St.domain}
    (hp : p ∈ Ioo (-T₁m) T₁p ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁)
    (haT : a ≤ -T₁m) (hbT : T₁p ≤ b) (hD₁r : D₁ < r) (hXp : X p ∈ (P none).flow.regularPart)
    (hdim : ∀ (φ : (P none).flow.RegularChart) (q : φ.Carrier) (τ : φ.times),
      φ.toSpaceTime (q, τ) = X p → φ.dim = St.dim)
    {ρ s : ℝ} (hs : 0 < s) (hsρ : 2 * s ≤ ρ)
    (hball : (regularSpacetime hI hIn hcompat none).sliceBall ⟨X p, hXp⟩ (2 * s) ⊆
      (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁ T₁m T₁p)
    {μ : ℕ → ℕ} (hμ : StrictMono μ) (ys : ∀ k, (P (some (St.sub (μ k)))).flow.SpaceTime)
    (hys : ∀ k (h : ((xs (St.sub (μ k))).time : ℝ) + p.1 ∈ (St.chart (μ k)).times),
      ys k = (St.chart (μ k)).toSpaceTime (St.toCarrier (μ k) p.2, ⟨_, h⟩))
    {α : ℝ} (hα : ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat none (X p) s) :
    ENNReal.ofReal α ≤
      liminf (fun k => regularBallVolume hI hIn hcompat (some (St.sub (μ k))) (ys k) ρ) atTop := by
  classical
  rcases p with ⟨σ, y₀⟩
  have : SigmaCompactSpace St.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 St.dim) St.domain.isOpen)
  have : BorelSpace St.domain := borelSpace_borelOf _
  have : Nonempty St.domain := ⟨y₀⟩
  set t : ℝ := (xInf.time : ℝ) + σ with ht
  have := SliceManifold.sigmaCompactSpace (F := (P none).flow) (t := t) (n := St.dim) (hI none)
    (hIn none)
  set 𝓢 := regularSpacetime hI hIn hcompat none
  set U₀ := riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ D₁
  have hσab : σ ∈ Ioo a b := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  -- the slice `X(σ, ·)`: times, regularity, the chart clause at `t`
  have htime : ∀ q ∈ Ioo (-T₁m) T₁p ×ˢ U₀, ((X q).time : ℝ) = (xInf.time : ℝ) + q.1 := by
    rintro ⟨σ', y⟩ hq
    obtain ⟨φ, W, -, hyW, -, δ, hδ, -, χ, -, hX⟩ := hiso (σ', y) hq
    obtain ⟨hσ, hX'⟩ := hX σ' (show σ' ∈ Ioo (σ' - δ) (σ' + δ) from ⟨by linarith, by linarith⟩)
    rw [(hX' y hyW).1]
    rfl
  have hreg : ∀ y ∈ U₀, X (σ, y) ∈ (P none).flow.regularPart := fun y hy => by
    obtain ⟨w, -, hw⟩ := himage ▸ mem_image_of_mem X
      (show (σ, y) ∈ Ioo (-T₁m) T₁p ×ˢ U₀ from ⟨hp.1, hy⟩)
    exact hw ▸ w.2
  have hsl : ∀ y ∈ U₀, ∃ φ : (P none).flow.RegularChart, ∃ W : Set St.domain, IsOpen W ∧
      y ∈ W ∧ W ⊆ U₀ ∧ ∃ χ : St.domain → φ.Carrier, ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧
      ∃ hφ : t ∈ φ.times, ∀ y' ∈ W, X (σ, y') = φ.toSpaceTime (χ y', ⟨t, hφ⟩) ∧
        ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y', (φ.metric t).inner (χ y')
          (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₁) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₂) =
          (St.limit σ).inner y' e₁ e₂ := fun y hy => by
    obtain ⟨φ, W, hWo, hyW, hWU, δ, hδ, -, χ, hχ, hX⟩ := hiso (σ, y) ⟨hp.1, hy⟩
    obtain ⟨hσ, hX'⟩ := hX σ (show σ ∈ Ioo (σ - δ) (σ + δ) from ⟨by linarith, by linarith⟩)
    exact ⟨φ, W, hWo, hyW, hWU, χ, hχ, hσ, hX'⟩
  -- the open set `U` of the slice over the `St.dim`-dimensional part of `R^∞_t`
  set V : Set (P none).flow.SpaceTime := range (fun w : SliceManifold (P none).flow t St.dim =>
    ((w : (P none).flow.regularPart) : (P none).flow.SpaceTime))
  set U : Set St.domain := {y | y ∈ U₀ ∧ X (σ, y) ∈ V}
  have hdimV : ∀ y ∈ U, ∀ φ : (P none).flow.RegularChart, ∀ χ : St.domain → φ.Carrier,
      ∀ hφ : t ∈ φ.times, X (σ, y) = φ.toSpaceTime (χ y, ⟨t, hφ⟩) →
        φ.dim = St.dim ∧ t ∈ φ.openTimes := fun y ⟨hy0, w, hw⟩ φ χ hφ hX =>
    ⟨w.dim_eq_of_toSpaceTime_eq φ hφ (hX.symm.trans hw.symm),
      φ.mem_openTimes_of_isRegularPoint (χ y, ⟨t, hφ⟩) (by rw [← hX]; exact hreg y hy0)⟩
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨φ, W, hWo, hyW, hWU, χ, -, hφ, hX⟩ := hsl y hy.1
    obtain ⟨hd, hop⟩ := hdimV y hy φ χ hφ (hX y hyW).1
    exact Filter.mem_of_superset (hWo.mem_nhds hyW) fun y' hy' => ⟨hWU hy',
      SliceManifold.mem_range_coe_iff.2 ⟨φ, ⟨hop, hd⟩, χ y', (hX y' hy').1.symm⟩⟩
  have hchart : ∀ y ∈ U, ∃ φ : (P none).flow.RegularChart, φ.dim = St.dim ∧
      ∃ W : Set St.domain, IsOpen W ∧ y ∈ W ∧ W ⊆ U ∧ ∃ χ : St.domain → φ.Carrier,
        ContMDiffOn (𝓡 St.dim) (𝓡 φ.dim) ∞ χ W ∧ ∃ hφ : t ∈ φ.times,
        ∀ y' ∈ W, X (σ, y') = φ.toSpaceTime (χ y', ⟨t, hφ⟩) ∧
          ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y', (φ.metric t).inner (χ y')
            (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₁) (mfderiv (𝓡 St.dim) (𝓡 φ.dim) χ y' e₂) =
            (St.limit σ).inner y' e₁ e₂ := fun y hy => by
    obtain ⟨φ, W, hWo, hyW, -, χ, hχ, hφ, hX⟩ := hsl y hy.1
    exact ⟨φ, (hdimV y hy φ χ hφ (hX y hyW).1).1, W ∩ U, hWo.inter hUo, ⟨hyW, hy⟩,
      inter_subset_right, χ, hχ.mono inter_subset_left, hφ, fun y' hy' => hX y' hy'.1⟩
  have hinjU : InjOn (fun y => X (σ, y)) U := fun y hy y' hy' he =>
    congrArg Prod.snd (hinj (show (σ, y) ∈ Ioo (-T₁m) T₁p ×ˢ U₀ from ⟨hp.1, hy.1⟩)
      (show (σ, y') ∈ Ioo (-T₁m) T₁p ×ˢ U₀ from ⟨hp.1, hy'.1⟩) he)
  have hy₀U : y₀ ∈ U := by
    refine ⟨hp.2, ?_⟩
    obtain ⟨φ, W, -, hyW, -, χ, -, hφ, hX⟩ := hsl y₀ hp.2
    have hop : t ∈ φ.openTimes := φ.mem_openTimes_of_isRegularPoint (χ y₀, ⟨t, hφ⟩)
      (by rw [← (hX y₀ hyW).1]; exact hXp)
    exact SliceManifold.mem_range_coe_iff.2
      ⟨φ, ⟨hop, hdim φ (χ y₀) ⟨t, hφ⟩ (hX y₀ hyW).1.symm⟩, χ y₀, (hX y₀ hyW).1.symm⟩
  -- `X(σ, ·)` as a partial diffeomorphism into the slice manifold
  obtain ⟨Φ, hsrc, hΦc, hdiff, hmet⟩ := exists_partialDiffeomorph_sliceManifold (St.limit σ) hUo
    hinjU (fun y hy => hreg y hy.1) hchart hy₀U
  set h := SliceManifold.metric (P none).flow t St.dim
  have hy₀' : y₀ ∈ Φ.source := hsrc ▸ hy₀U
  have hz : ((Φ y₀ : SliceManifold (P none).flow t St.dim) : (P none).flow.regularPart) =
      ⟨X (σ, y₀), hXp⟩ := Subtype.ext (hΦc y₀ hy₀U)
  have ht0 : 𝓢.time ⟨X (σ, y₀), hXp⟩ = t := by
    rw [← hz]
    exact (Φ y₀).2.1
  have hd : ∀ w : SliceManifold (P none).flow t St.dim,
      𝓢.sliceEDist t ⟨X (σ, y₀), hXp⟩ w = riemannianEDistOf h (Φ y₀) w := fun w => by
    rw [← hz, SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none)]
  -- the slice balls of radius `≤ 3s/2` about `X p` lie in the target
  set R : ℝ := 3 / 2 * s with hRdef
  have hR : 0 < R := by positivity
  have hsR : s < R := by linarith
  have hR2 : R < 2 * s := by linarith
  have hball' : riemannianClosedBallOf h (Φ y₀) R ⊆ Φ.target := fun w hw => by
    have hw2 : (w : (P none).flow.regularPart) ∈ 𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ (2 * s) := by
      refine ⟨w.2.1.trans ht0.symm, ?_⟩
      rw [ht0, hd]
      exact lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hR2)
    have hmem : ((w : (P none).flow.regularPart) : (P none).flow.SpaceTime) ∈
        X '' (Ioo (-T₁m) T₁p ×ˢ U₀) := by
      rw [himage]
      exact ⟨_, hball hw2, rfl⟩
    obtain ⟨⟨σ', y⟩, hq, hqw⟩ := hmem
    have hσ' : σ' = σ := by
      have h1 := htime (σ', y) hq
      rw [hqw] at h1
      have h2 : (((w : (P none).flow.regularPart) : (P none).flow.SpaceTime).time : ℝ) = t := w.2.1
      linarith
    rw [hσ'] at hqw
    have hyU : y ∈ U := ⟨hq.2, w, hqw.symm⟩
    have hyw : Φ y = w := SliceManifold.ext (Subtype.ext ((hΦc y hyU).trans hqw))
    exact hyw ▸ Φ.map_source' (hsrc ▸ hyU)
  -- the open set `E` over `B(X p, s)`, and the floor `|B_{R^∞}(X p, s)| ≤ |E|`
  set B := riemannianBallOf h (Φ y₀) s
  have hBR : B ⊆ riemannianClosedBallOf h (Φ y₀) R := fun w hw =>
    le_of_lt (lt_trans hw ((ENNReal.ofReal_lt_ofReal_iff hR).2 hsR))
  set E := U ∩ Φ ⁻¹' B
  have hEo : IsOpen E := (hsrc ▸ Φ.contMDiffOn.continuousOn).isOpen_inter_preimage hUo
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const)
  have hEB : B ⊆ Φ '' E := fun w hw => by
    have hwt := hball' (hBR hw)
    refine ⟨Φ.symm w, ⟨hsrc ▸ Φ.map_target' hwt, ?_⟩, Φ.right_inv' hwt⟩
    have e : (Φ : St.domain → SliceManifold (P none).flow t St.dim) (Φ.symm w) = w :=
      Φ.right_inv' hwt
    change Φ (Φ.symm w) ∈ B
    rw [e]
    exact hw
  have hfloor : ENNReal.ofReal α ≤ riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) E := by
    refine hα.trans ?_
    rw [regularBallVolume, dite_eq_left hXp]
    have hrange : 𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ s ⊆
        range (SliceManifold.val : SliceManifold (P none).flow t St.dim → _) := fun w hw => by
      have hw2 := (𝓢.mem_sliceBall.1 hw).2
      rw [ht0, ← hz] at hw2
      exact SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI none) (hIn none) (hcompat none) _
        (hw2.trans ENNReal.ofReal_lt_top)
    have hpre : SliceManifold.val ⁻¹' 𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ s ⊆ Φ '' E := fun w hw =>
      hEB (by
        have hw2 := (𝓢.mem_sliceBall.1 hw).2
        rw [ht0, hd] at hw2
        exact hw2)
    calc 𝓢.sliceVolume (((X (σ, y₀)).time : ℝ)) (𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ s)
        = 𝓢.sliceVolume t (𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ s) := congrArg (𝓢.sliceVolume · _) ht0
      _ ≤ riemannianVolumeMeasure (𝓡 St.dim) (SliceManifold (P none).flow t St.dim) h
          (SliceManifold.val ⁻¹' 𝓢.sliceBall ⟨X (σ, y₀), hXp⟩ s) :=
        sliceVolume_le_volume_sliceManifold (hI none) (hIn none) (hcompat none) hrange
      _ ≤ riemannianVolumeMeasure (𝓡 St.dim) (SliceManifold (P none).flow t St.dim) h (Φ '' E) :=
        measure_mono hpre
      _ = riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) E :=
        (Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injOn_local_isometry (St.limit σ) h
          Φ ⟨U, hUo⟩ hdiff (fun a ha b hb hab => Φ.injOn (hsrc ▸ ha) (hsrc ▸ hb) hab) hmet
          hEo.measurableSet inter_subset_left).symm
  -- the stage side, for every `L ∈ (1, 4]`
  have hK : IsCompact (closure U₀) := (St.ball D₁ hD₁r).1
  have hUK : U ⊆ closure U₀ := fun y hy => subset_closure hy.1
  have hsym : ∀ x ∈ riemannianClosedBallOf h (Φ y₀) R, ∀ v : TangentSpace (𝓡 St.dim) x,
      (St.limit σ).inner (Φ.symm x) (mfderiv (𝓡 St.dim) (𝓡 St.dim) Φ.symm x v)
        (mfderiv (𝓡 St.dim) (𝓡 St.dim) Φ.symm x v) = h.inner x v v := fun x hx v =>
    symm_inner_self_eq (St.limit σ) h Φ (fun y hy => hmet y (hsrc ▸ hy)) (hball' hx) v
  set n := Module.finrank ℝ (EuclideanSpace ℝ (Fin St.dim))
  have key : ∀ L : ℝ, 1 < L → L ≤ 4 → ∀ᶠ k in atTop,
      ∃ hk : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).times,
        riemannianVolumeMeasure (𝓡 St.dim) St.domain (St.limit σ) E ≤
          ENNReal.ofReal (Real.sqrt (L ^ n)) * regularBallVolume hI hIn hcompat (some (St.sub k))
            ((St.chart k).toSpaceTime (St.toCarrier k y₀, ⟨_, hk⟩)) ρ := by
    intro L hL1 hL4
    filter_upwards [St.metric_tendsto _ hK 0 (1 - L⁻¹) (by linarith [inv_lt_one_of_one_lt₀ hL1])]
      with k hk
    have hint : ((xs (St.sub k)).time : ℝ) + σ ∈ interior (St.chart k).times :=
      interior_maximal (t := Ioo (((xs (St.sub k)).time : ℝ) + a) ((xs (St.sub k)).time + b))
        (fun s' hs' => by
          simpa using St.times_mem k (s' - (xs (St.sub k)).time)
            ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)
        isOpen_Ioo ⟨by linarith [hσab.1], by linarith [hσab.2]⟩
    have hop : ((xs (St.sub k)).time : ℝ) + σ ∈ (St.chart k).openTimes :=
      ⟨interior_subset hint, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint)⟩
    refine ⟨hop.1, ?_⟩
    set gk := (St.chart k).metric (((xs (St.sub k)).time : ℝ) + σ)
    set f := St.toCarrier k
    have hf := St.isLocalDiffeomorph k
    have hcomp : ∀ x ∈ closure U₀, ∀ w : TangentSpace (𝓡 St.dim) x,
        (St.limit σ).inner x w w ≤ L * (localPullMetric gk f hf).inner x w w ∧
          (localPullMetric gk f hf).inner x w w ≤ L * (St.limit σ).inner x w w := fun x hx w =>
      inner_comparison_of_metricDerivNormSupOn_lt hK hL1 (hk σ (Ioo_subset_Icc_self hσab)) hx w
    let F' := Φ.symm.trans (partialDiffeomorphOfInjOnOpen f isOpen_univ
      (hf.isLocalDiffeomorphOn _) (St.injective k).injOn)
    have hupper : ∀ x ∈ riemannianClosedBallOf h (Φ y₀) R, ∀ v : TangentSpace (𝓡 St.dim) x,
        gk.inner (F' x) (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) F' x v)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) F' x v) ≤ 2 ^ 2 * h.inner x v v := by
      intro x hx v
      have hxt := hball' hx
      have hdF : mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) F' x v =
          mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) f (Φ.symm x)
            (mfderiv (𝓡 St.dim) (𝓡 St.dim) Φ.symm x v) :=
        mfderiv_comp_apply x ((hf (Φ.symm x)).mdifferentiableAt (by simp))
          (Φ.symm.mdifferentiableAt (by simp) hxt) v
      have h1 := (hcomp (Φ.symm x) (hUK (hsrc ▸ Φ.map_target' hxt))
        (mfderiv (𝓡 St.dim) (𝓡 St.dim) Φ.symm x v)).2
      rw [localPullMetric_inner, hsym x hx v] at h1
      rw [hdF]
      change gk.inner (f (Φ.symm x)) _ _ ≤ _
      exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num; linarith)
        (metric_inner_self_nonneg h x v))
    have himg : f '' E ⊆ riemannianBallOf gk (f y₀) ρ := by
      rintro _ ⟨y, hy, rfl⟩
      have hyB : Φ y ∈ B := hy.2
      have hdist := PDE.RicciFlow.Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball h
        gk F' (Φ y₀) (Φ y) hR two_pos (fun x hx => ⟨hball' hx, mem_univ _⟩) hupper
        (lt_trans hyB ((ENNReal.ofReal_lt_ofReal_iff hR).2 hsR))
      have e1 : F' (Φ y₀) = f y₀ := congrArg f (Φ.left_inv' hy₀')
      have e2 : F' (Φ y) = f y := congrArg f (Φ.left_inv' (hsrc ▸ hy.1))
      rw [e1, e2] at hdist
      change riemannianEDistOf gk (f y₀) (f y) < ENNReal.ofReal ρ
      calc riemannianEDistOf gk (f y₀) (f y)
          ≤ ENNReal.ofReal 2 * riemannianEDistOf h (Φ y₀) (Φ y) := hdist
        _ < ENNReal.ofReal 2 * ENNReal.ofReal s :=
            (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).2 hyB
        _ ≤ ENNReal.ofReal ρ := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal hsρ
    have hiso := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (localPullMetric gk f hf) gk f hf (St.injective k)
      (fun x w w' => localPullMetric_inner gk f hf x w w') hEo.measurableSet
    have hle := Measure.le_iff'.1 (volumeMeasure_restrict_le (localPullMetric gk f hf)
      (St.limit σ) (zero_lt_one.trans hL1) hEo.measurableSet fun x hx w =>
        (hcomp x (hUK hx.1) w).1) E
    rw [Measure.restrict_apply_self, Measure.smul_apply, Measure.restrict_apply_self,
      smul_eq_mul] at hle
    have hxk : (St.chart k).toSpaceTime (f y₀, ⟨_, hop.1⟩) ∈
        (P (some (St.sub k))).flow.regularPart :=
      ((St.chart k).toRegularPartChart (f y₀, ⟨_, hop⟩)).2
    rw [regularBallVolume, dite_eq_left hxk]
    calc _ ≤ ENNReal.ofReal (Real.sqrt (L ^ n)) * riemannianVolumeMeasure (𝓡 St.dim) St.domain
          (localPullMetric gk f hf) E := hle
      _ = ENNReal.ofReal (Real.sqrt (L ^ n)) * riemannianVolumeMeasure (𝓡 (St.chart k).dim)
          (St.chart k).Carrier gk (f '' E) := by rw [hiso]
      _ ≤ ENNReal.ofReal (Real.sqrt (L ^ n)) * riemannianVolumeMeasure (𝓡 (St.chart k).dim)
          (St.chart k).Carrier gk (riemannianBallOf gk (f y₀) ρ) :=
        mul_le_mul_right (measure_mono himg) _
      _ ≤ _ := mul_le_mul_right ((St.chart k).volume_riemannianBallOf_le_sliceVolume (hI _)
          (hIn _) (hcompat _) (f y₀) hop ρ) _
  -- `L → 1`
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [ENNReal.ofReal_eq_zero.2 hα0]
    exact bot_le
  refine le_of_forall_lt fun c hc => ?_
  have hcT : c ≠ ⊤ := ne_top_of_lt hc
  have hβα : c.toReal < α := by
    have h1 := (ENNReal.toReal_lt_toReal hcT ENNReal.ofReal_ne_top).2 hc
    rwa [ENNReal.toReal_ofReal hα0.le] at h1
  have hcont : ContinuousAt (fun L : ℝ => c.toReal * Real.sqrt (L ^ n)) 1 :=
    (continuous_const.mul (continuous_pow n).sqrt).continuousAt
  obtain ⟨L, ⟨hLc, hL4⟩, hL1⟩ := ((((hcont.eventually (gt_mem_nhds
    (by simpa using hβα))).and (Iic_mem_nhds (show (1 : ℝ) < 4 by norm_num))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  have hL1' : (1 : ℝ) < L := hL1
  have hsL : 0 < Real.sqrt (L ^ n) := Real.sqrt_pos.2 (pow_pos (by linarith) n)
  have h1 : c < ENNReal.ofReal (α / Real.sqrt (L ^ n)) := by
    rw [← ENNReal.ofReal_toReal hcT]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hα0 hsL)).2 ((lt_div_iff₀ hsL).2 hLc)
  refine h1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hμ.tendsto_atTop.eventually (key L hL1' hL4)] with k ⟨hk, hle⟩
  rw [hys k hk, ENNReal.ofReal_div_of_pos hsL]
  exact ENNReal.div_le_of_le_mul' (hfloor.trans hle)

end Stage

end Bamler.MetricFlow.SmoothConvergence
