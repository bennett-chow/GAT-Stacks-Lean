/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CommonDomainCurvatureCollar
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Strict curvature-cylinder continuation for the full sequence

Buffered canonical extraction supplies a fixed positive gain before any bad
subsequence is chosen. Applied to the entire cylinder predicate, it gives an
eventual bound on a larger closed ball and an earlier closed time interval.
No curvature vanishing, finite iteration or original-reference entropy
conclusion is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity

/-- Earlier lower time after one curvature continuation step. -/
def curvatureContinuationTime (ε ρ s : ℝ) : ℝ :=
  ρ + (1 - ε ^ 2 / 16) * (s - ρ)

/-- Interior time at which the uniform common-source radius starts. -/
def curvatureContinuationTheta (ε ρ s t : ℝ) : ℝ :=
  s + min (ε ^ 2 * (s - ρ) / 64) ((t - s) / 2)

/-- Admissible half-radius used in one continuation step. -/
def curvatureContinuationRadius (ε ρ s t : ℝ) : ℝ :=
  ε * Real.sqrt (curvatureContinuationTheta ε ρ s t - (ρ + (s - ρ) / 2)) / 2

/-- Spatial gain, independent of the old cylinder radius and curvature bound. -/
def curvatureContinuationGain (n : ℕ) (ε ρ s t : ℝ) : ℝ :=
  curvatureRadiusCollarWidth n (curvatureContinuationRadius ε ρ s t)
    (curvatureContinuationTheta ε ρ s t) t / 4

/-- Curvature bound after one continuation step. -/
def curvatureContinuationBound (ε ρ s t : ℝ) : ℝ :=
  (curvatureContinuationRadius ε ρ s t)⁻¹ ^ 2

private theorem continuation_scalars {ε ρ s t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hρs : ρ < s) (hst : s < t) :
    let σ := ρ + (s - ρ) / 2
    let θ := curvatureContinuationTheta ε ρ s t
    let α := (s + θ) / 2
    let r := curvatureContinuationRadius ε ρ s t
    let s' := curvatureContinuationTime ε ρ s
    ρ < σ ∧ σ < s ∧ s < α ∧ α < θ ∧ θ < t ∧
      0 < r ∧ ρ < s' ∧ s' < s ∧ θ - r ^ 2 ≤ s' := by
  dsimp only
  let η := min (ε ^ 2 * (s - ρ) / 64) ((t - s) / 2)
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
  have hη : 0 < η := lt_min
    (div_pos (mul_pos hεsq (sub_pos.mpr hρs)) (by norm_num))
    (half_pos (sub_pos.mpr hst))
  have hηleft : η ≤ ε ^ 2 * (s - ρ) / 64 := min_le_left _ _
  have hηright : η ≤ (t - s) / 2 := min_le_right _ _
  have hθ : curvatureContinuationTheta ε ρ s t = s + η := rfl
  have hσθ : 0 ≤ curvatureContinuationTheta ε ρ s t - (ρ + (s - ρ) / 2) := by
    rw [hθ]; linarith only [hρs, hη]
  have hr : 0 < curvatureContinuationRadius ε ρ s t := by
    apply half_pos
    apply mul_pos hε
    apply Real.sqrt_pos.mpr
    rw [hθ]; linarith only [hρs, hη]
  have hrsq : (curvatureContinuationRadius ε ρ s t) ^ 2 =
      ε ^ 2 * (curvatureContinuationTheta ε ρ s t - (ρ + (s - ρ) / 2)) / 4 := by
    dsimp only [curvatureContinuationRadius]
    rw [div_pow, mul_pow, Real.sq_sqrt hσθ]
    norm_num
  have hεprod : 0 < ε ^ 2 * (s - ρ) := mul_pos hεsq (sub_pos.mpr hρs)
  have hεprod_le : ε ^ 2 * (s - ρ) ≤ s - ρ :=
    (mul_le_mul_of_nonneg_right hεsq1 (sub_nonneg.mpr hρs.le)).trans_eq (one_mul _)
  have hηprod : 0 ≤ ε ^ 2 * η := mul_nonneg hεsq.le hη.le
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, hr, ?_, ?_, ?_⟩
  · rw [hθ]; linarith only [hη]
  · rw [hθ]; linarith only [hη]
  · rw [hθ]; linarith only [hηright, hst]
  · dsimp only [curvatureContinuationTime]
    nlinarith only [hρs, hεprod_le]
  · dsimp only [curvatureContinuationTime]
    nlinarith only [hεprod]
  · rw [hrsq, hθ]
    dsimp only [curvatureContinuationTime]
    nlinarith only [hηleft, hηprod, hεprod]

private theorem eventually_of_subsequence_eventually (P : ℕ → Prop)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ j in atTop, P (φ (ψ j))) :
    ∀ᶠ j in atTop, P j := by
  classical
  by_contra hP
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hP)
  obtain ⟨ψ, _, hgood⟩ := h φ hφ
  obtain ⟨j, hj⟩ := hgood.exists
  exact hbad (ψ j) hj

universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- One fixed-model epsilon gives a strict earlier-time and larger-ball
continuation for the FULL sequence. The gain and new coefficient precede all
geometry, old radii and old curvature coefficients. The hypothesis uses the
actual canonical kernel on the full original domain at the original reference.
No extracted limit, radius, capture or entropy propagation is supplied. -/
theorem exists_canonical_curvature_cylinder_continuation :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (ρ s t : ℝ), ρ < s → s < t →
        ρ < curvatureContinuationTime ε ρ s ∧ curvatureContinuationTime ε ρ s < s ∧
        0 < curvatureContinuationGain (Module.finrank ℝ E) ε ρ s t ∧
        0 < curvatureContinuationBound ε ρ s t ∧
        ∀ (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
          (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
          (_ : ∀ j, IsSolutionOn (S j))
          (hcompact : ∀ j, CompactSpace (X.obj j).M)
          (hconn : ∀ j, ConnectedSpace (X.obj j).M)
          (hinterval : OrdConnected D.carrier),
          interior D.carrier ⊆ D.regular →
          ∀ (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
            (S j).base.metric D.carrier),
          let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
            let : CompactSpace (X.obj j).M := hcompact j
            let : ConnectedSpace (X.obj j).M := hconn j
            intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
          ∀ (a b R C : ℝ), Icc a b ⊆ D.carrier → a ≤ ρ → t ≤ b →
            0 < R → 0 < C →
            (∀ j, (S j).base.metric t = (X.obj j).metric) →
            (∀ᶠ j in atTop, ∀ v ∈ Icc s t,
              ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
                curvDerivNormSq 0 ((S j).base.metric v) x ≤ C ^ 2) →
            Tendsto (fun j =>
              let : CompactSpace (X.obj j).M := hcompact j
              pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint)
              atTop (𝓝 0) →
            ∀ᶠ j in atTop, ∀ v ∈ Icc (curvatureContinuationTime ε ρ s) t,
              ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint
                  (R + curvatureContinuationGain (Module.finrank ℝ E) ε ρ s t),
                curvDerivNorm 0 ((S j).base.metric v) x ≤ curvatureContinuationBound ε ρ s t ∧
                curvDerivNormSq 0 ((S j).base.metric v) x ≤
                  (curvatureContinuationBound ε ρ s t) ^ 2 := by
  obtain ⟨ε, hε, hε1, hstep⟩ :=
    exists_canonical_buffered_connected_curvature_collar.{u, uE} (E := E)
  refine ⟨ε, hε, hε1, ?_⟩
  intro ρ s t hρs hst
  let σ := ρ + (s - ρ) / 2
  let θ := curvatureContinuationTheta ε ρ s t
  let α := (s + θ) / 2
  let r := curvatureContinuationRadius ε ρ s t
  let d := curvatureRadiusCollarWidth (Module.finrank ℝ E) r θ t
  obtain ⟨hρσ, hσs, hsα, hαθ, hθt, hr, hρnew, hnews, htime⟩ :=
    continuation_scalars hε hε1 hρs hst
  have hd : 0 < d := curvatureRadiusCollarWidth_pos _ hr
  have hgain : 0 < curvatureContinuationGain (Module.finrank ℝ E) ε ρ s t :=
    div_pos hd (by norm_num)
  have hbound : 0 < curvatureContinuationBound ε ρ s t := sq_pos_of_pos (inv_pos.mpr hr)
  refine ⟨hρnew, hnews, hgain, hbound, ?_⟩
  intro X D S hS hcompact hconn hinterval hregular hflow K
    a b R C hcarrier haρ htb hR hC hterminal hcurv hN
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  let m := min (R / 2) (d / 4)
  let A := R - m
  let Rmid := (A + R) / 2
  have hm : 0 < m := lt_min (half_pos hR) (div_pos hd (by norm_num))
  have hmR : m ≤ R / 2 := min_le_left _ _
  have hmd : m ≤ d / 4 := min_le_right _ _
  have hA : 0 ≤ A := by dsimp only [A]; linarith only [hR, hmR]
  have hAR : A < Rmid := by dsimp only [Rmid, A]; linarith only [hm]
  have hmidR : Rmid < R := by dsimp only [Rmid, A]; linarith only [hm]
  have hballgain : R + d / 4 ≤ A + d / 2 := by
    dsimp only [A]; linarith only [hmd]
  apply eventually_of_subsequence_eventually
  intro φ hφ
  have hcurvφ := hφ.tendsto_atTop.eventually hcurv
  have hNφ := hN.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, P, hP, Psi, L, G, core, hsource, hbase, himage,
    hL, hG, hGt, hpull, hconv, hcore, hcorene, hcorebase, hcapture, hcurvlim,
    _, _, hcollar⟩ := hstep (X.subseq φ) (fun j => S (φ j)) (fun j => hS (φ j))
      (fun j => hcompact (φ j)) (fun j => hconn (φ j)) hinterval hregular
      (fun j => hflow (φ j)) a b s α t (t - ρ) R Rmid A C σ θ hcarrier
      (haρ.trans hρs.le) hsα (hαθ.trans hθt) htb (sub_pos.mpr (hρs.trans hst))
      (by simpa only [sub_sub_cancel] using haρ)
      (by simpa only [sub_sub_cancel] using hρσ) (hσs.trans (hsα.trans hαθ)) hαθ hθt
      hA hAR hmidR hC (fun j => hterminal (φ j)) hcurvφ
      (by simpa only [sub_sub_cancel, Function.comp_def, K,
        PointedRiemannianSeq.subseq] using! hNφ)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hcollar] with j hj
  intro v hv x hx
  have hvD : v ∈ D.carrier := hcarrier
    ⟨haρ.trans (hρnew.le.trans hv.1), hv.2.trans htb⟩
  have hvtime : v ∈ Icc (θ - r ^ 2) (t + r ^ 2) :=
    ⟨htime.trans hv.1, hv.2.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  have hx' : x ∈ riemannianClosedBallOf ((S (φ (ψ j))).base.metric t)
      (X.obj (φ (ψ j))).basepoint (A + d / 2) := by
    rw [hterminal]
    exact riemannianClosedBallOf_mono _ _ hballgain hx
  exact hj.2.2 v hvD hvtime x hx'

end RicciFlow.Bamler.Regularity
