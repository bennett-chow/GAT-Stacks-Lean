/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedWeakEvolution
import RicciFlow.Analysis.Parabolic.TimeSobolev.RelativeTestSecantIdentity

/-! # Signed chain rules for actual native nested evolutions -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

-- Share the derived geometric instances across the construction and expanded contract.
private local instance : CompleteSpace E := inferInstance
private local instance : IsManifold I 1 M := inferInstance
private local instance : BoundarylessManifold I M := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I ∞ U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I 1 U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : T2Space U := inferInstance


private lemma pair_time_dual
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}
    (p : timeH1 (X →L[ℝ] ℝ) T) (q : timeH1 (Y →L[ℝ] ℝ) T) :
    ∃ w : timeH1 ((X × Y) →L[ℝ] ℝ) T,
      (∀ z, w.initial z = p.initial z.1 + q.initial z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a b, w.toFun t (a, b) = p.toFun t a + q.toFun t b) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b, w.deriv t (a, b) = p.deriv t a + q.deriv t b) := by
  let A := (ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (ContinuousLinearMap.fst ℝ X Y)
  let B := (ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip (ContinuousLinearMap.snd ℝ X Y)
  obtain ⟨a, ha0, hat, had⟩ := exists_timeH1_comp_clm A p
  obtain ⟨b, hb0, hbt, hbd⟩ := exists_timeH1_comp_clm B q
  refine ⟨a + b, ?_, ?_, ?_⟩
  · intro z
    rw [timeH1.initial_add, ha0, hb0]
    rfl
  · intro t ht x y
    rw [timeH1.toFun_add _ _ ht, hat t ht, hbt t ht]
    rfl
  · filter_upwards [had, hbd, Lp.coeFn_add a.deriv b.deriv] with t hat hbt hadd
    intro x y
    simp only [timeH1.deriv_add, hadd, Pi.add_apply, hat, hbt]
    rfl

private lemma relative_pair_chain
    {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (hT : 0 < T) (Jv : V →ₗᵢ[ℝ] X) (Js : W →ₗᵢ[ℝ] Y)
    (m f : ℝ → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ) (u : ℝ → X × Y)
    (p : timeH1 ((X × Y) →L[ℝ] ℝ) T)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ a b, p.toFun t (Jv a, Js b) = m t (u t) (Jv a, Js b))
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ a b, p.deriv t (Jv a, Js b) = f t (u t) (Jv a, Js b))
    (Z : ℝ → X × Y) (hZ : MemLp Z 2 volume)
    (hrel : ∀ᵐ t ∂volume, ∃ a b, (Jv a, Js b) = Z t)
    (e : ℝ → ℝ) (he : Integrable e volume)
    (hc : (fun t => m t (u t) (Z t)) =ᵐ[timeMeasure T] e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηn : ∀ t, 0 ≤ η t)
    (C : ℝ → ℝ → ℝ) (ell : ℝ)
    (hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) volume)
    (hClim : Tendsto (fun h : ℝ => ∫ t, η t * C h t) (𝓝[≠] 0) (𝓝 ell))
    (hsec : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * m t (u t) ((Icc (0 : ℝ) T).indicator Z (t + h) -
        (Icc (0 : ℝ) T).indicator Z t) ≤ e (t + h) - e t + h * C h t) :
    Integrable (fun t => _root_.deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * f t (u t) (Z t)) (timeMeasure T) ∧
    (∫ t, _root_.deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * f t (u t) (Z t) ∂timeMeasure T) + ell = 0 := by
  let R := (Jv.toContinuousLinearMap.prodMap Js.toContinuousLinearMap).range
  have hpR : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.toFun t z = m t (u t) z := by
    filter_upwards [hp] with t ht
    rintro z ⟨⟨a, b⟩, rfl⟩
    exact ht a b
  have hdR : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.deriv t z = f t (u t) z := by
    filter_upwards [hd] with t ht
    rintro z ⟨⟨a, b⟩, rfl⟩
    exact ht a b
  have hZR : ∀ᵐ t ∂volume, Z t ∈ R := by
    filter_upwards [hrel] with t ht
    obtain ⟨a, b, hab⟩ := ht
    exact ⟨(a, b), hab⟩
  exact p.chain_identity_of_relative_secant hT R m f u hpR hdR Z hZ hZR e he hc
    η hη hηc hηs hηn C ell hCi hClim hsec


private lemma paired_relative_forms
    {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (Jv : V →ₗᵢ[ℝ] X) (Js : W →ₗᵢ[ℝ] Y)
    (mv fv : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (ms es : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (v : ℝ → X) (s : ℝ → Y) (p : timeH1 (X →L[ℝ] ℝ) T) (q : timeH1 (Y →L[ℝ] ℝ) T)
    (hvm : ∀ᵐ t ∂timeMeasure T, ∀ a, p.toFun t (Jv a) = mv t (v t) (Jv a))
    (hvf : ∀ᵐ t ∂timeMeasure T, ∀ a, p.deriv t (Jv a) = fv t (v t) (Jv a))
    (hsm : ∀ᵐ t ∂timeMeasure T, ∀ b, q.toFun t (Js b) = ms t (s t) (Js b))
    (hsf : ∀ᵐ t ∂timeMeasure T, ∀ b, q.deriv t (Js b) = -es t (s t) (Js b)) :
    let iv := ContinuousLinearMap.fst ℝ X Y
    let is := ContinuousLinearMap.snd ℝ X Y
    let m := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let f := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    ∃ w : timeH1 ((X × Y) →L[ℝ] ℝ) T,
      (∀ z, w.initial z = p.initial z.1 + q.initial z.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a b, w.toFun t (a, b) = p.toFun t a + q.toFun t b) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b,
        w.toFun t (Jv a, Js b) = m t (v t, s t) (Jv a, Js b)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ a b,
        w.deriv t (Jv a, Js b) = f t (v t, s t) (Jv a, Js b)) := by
  intro iv is m f
  obtain ⟨w, hwi, hwt, hwd⟩ := pair_time_dual p q
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨w, hwi, hwt, ?_, ?_⟩
  · filter_upwards [ht, hvm, hsm] with t htK hvmt hsmt
    intro a b
    rw [hwt t htK, hvmt, hsmt]
    rfl
  · filter_upwards [hwd, hvf, hsf] with t hwdt hvft hsft
    intro a b
    rw [hwdt, hvft, hsft]
    exact (sub_eq_add_neg _ _).symm

section NativeDifferenceData
variable {X U Y V A AU B BU : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup A] [InnerProductSpace ℝ A]
variable [NormedAddCommGroup AU] [InnerProductSpace ℝ AU]
variable [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable [NormedAddCommGroup BU] [InnerProductSpace ℝ BU]

private def differenceData {T : ℝ} (hT : 0 < T)
    (J : U →ₗᵢ[ℝ] X) (L : AU →ₗᵢ[ℝ] A) (j : X →L[ℝ] A) (jU : U →L[ℝ] AU)
    (m f : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (mass2 : Icc (0 : ℝ) T → A →L[ℝ] A →L[ℝ] ℝ)
    (P : C(Icc (0 : ℝ) T, A)) (PU : C(Icc (0 : ℝ) T, AU))
    (Q : ℝ → X) (QU : ℝ → U) (u : A) (v : AU) : Prop :=
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    ∃ w : timeH1 (X →L[ℝ] ℝ) T,
      (∀ᵐ t ∂ν, ∀ z, w.toFun t (J z) = m (pt t) (Q t - J (QU t)) (J z)) ∧
      (∀ᵐ t ∂ν, ∀ z, w.deriv t (J z) = f (pt t) (Q t - J (QU t)) (J z)) ∧
      (∀ y, w.initial y = ⟪u - L v, j (J (J.toContinuousLinearMap.adjoint y))⟫_ℝ) ∧
      (∀ t z, mass2 t (P t - L (PU t)) (j (J z)) = w.toFun t (J z)) ∧
      P ⟨0, le_rfl, hT.le⟩ = u ∧ PU ⟨0, le_rfl, hT.le⟩ = v ∧
      (fun t => P (pt t)) =ᵐ[ν] (fun t => j (Q t)) ∧
      (fun t => PU (pt t)) =ᵐ[ν] (fun t => jU (QU t)) ∧
      ((∀ z, ⟪u - L v, j (J z)⟫_ℝ = 0) → w.initial = 0)

private def pairedData {T : ℝ} (hT : 0 < T)
    (Jv : U →ₗᵢ[ℝ] X) (Js : V →ₗᵢ[ℝ] Y) (Lv : AU →ₗᵢ[ℝ] A) (Ls : BU →ₗᵢ[ℝ] B)
    (jv : X →L[ℝ] A) (jvU : U →L[ℝ] AU) (js : Y →L[ℝ] B) (jsU : V →L[ℝ] BU)
    (mv fv : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (ms es : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (mv2 : Icc (0 : ℝ) T → A →L[ℝ] A →L[ℝ] ℝ)
    (ms2 : Icc (0 : ℝ) T → B →L[ℝ] B →L[ℝ] ℝ)
    (Pv : C(Icc (0 : ℝ) T, A)) (PvU : C(Icc (0 : ℝ) T, AU))
    (Ps : C(Icc (0 : ℝ) T, B)) (PsU : C(Icc (0 : ℝ) T, BU))
    (Vv : ℝ → X) (Uv : ℝ → U) (Vs : ℝ → Y) (Us : ℝ → V)
    (uv : A) (uvU : AU) (us : B) (usU : BU) : Prop :=
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let iv := ContinuousLinearMap.fst ℝ X Y
    let is := ContinuousLinearMap.snd ℝ X Y
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let dv := fun t => Vv t - Jv (Uv t)
    let ds := fun t => Vs t - Js (Us t)
    let d : ℝ → X × Y := fun t => (dv t, ds t)
    ∃ w : timeH1 ((X × Y) →L[ℝ] ℝ) T,
      (∀ᵐ t ∂ν, ∀ a b,
        w.toFun t (Jv a, Js b) = mass (pt t) (d t) (Jv a, Js b)) ∧
      (∀ᵐ t ∂ν, ∀ a b,
        w.deriv t (Jv a, Js b) = flux (pt t) (d t) (Jv a, Js b)) ∧
      (∀ y, w.initial y =
        ⟪uv - Lv uvU, jv (Jv (Jv.toContinuousLinearMap.adjoint y.1))⟫_ℝ +
          ⟪us - Ls usU, js (Js (Js.toContinuousLinearMap.adjoint y.2))⟫_ℝ) ∧
      (∀ (t : Icc (0 : ℝ) T) a b, w.toFun t (Jv a, Js b) =
        mv2 t (Pv t - Lv (PvU t)) (jv (Jv a)) +
          ms2 t
            (Ps t - Ls (PsU t)) (js (Js b))) ∧
      Pv ⟨0, le_rfl, hT.le⟩ = uv ∧
      PvU ⟨0, le_rfl, hT.le⟩ = uvU ∧
      Ps ⟨0, le_rfl, hT.le⟩ = us ∧
      PsU ⟨0, le_rfl, hT.le⟩ = usU ∧
      (fun t => Pv (pt t)) =ᵐ[ν] (fun t => jv (Vv t)) ∧
      (fun t => PvU (pt t)) =ᵐ[ν] (fun t => jvU (Uv t)) ∧
      (fun t => Ps (pt t)) =ᵐ[ν] (fun t => js (Vs t)) ∧
      (fun t => PsU (pt t)) =ᵐ[ν] (fun t => jsU (Us t)) ∧
      (((∀ a, ⟪uv - Lv uvU, jv (Jv a)⟫_ℝ = 0) ∧
        (∀ b, ⟪us - Ls usU, js (Js b)⟫_ℝ = 0)) → w.initial = 0) ∧
      ∀ (W : ℝ → X × Y), MemLp W 2 volume →
        (∀ᵐ t ∂volume, ∃ a b, (Jv a, Js b) = W t) →
        ∀ (Eₑ : ℝ → ℝ), Integrable Eₑ volume →
        (fun t => mass (pt t) (d t) (W t)) =ᵐ[ν] Eₑ →
        ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
          ∀ (Cₑ : ℝ → ℝ → ℝ) (ell : ℝ),
            (∀ᶠ h : ℝ in 𝓝[≠] 0,
              Integrable (fun t => η t * Cₑ h t) volume) →
            Tendsto (fun h : ℝ => ∫ t, η t * Cₑ h t)
              (𝓝[≠] 0) (𝓝 ell) →
            (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ),
              t ∈ tsupport η →
                2 * mass (pt t) (d t)
                  ((Icc (0 : ℝ) T).indicator W (t + h) -
                    (Icc (0 : ℝ) T).indicator W t) ≤
                  Eₑ (t + h) - Eₑ t + h * Cₑ h t) →
            Integrable (fun t => _root_.deriv η t * Eₑ t) ν ∧
            Integrable (fun t => η t * flux (pt t) (d t) (W t)) ν ∧
            (∫ t, _root_.deriv η t * Eₑ t ∂ν) +
              2 * (∫ t, η t * flux (pt t) (d t) (W t) ∂ν) + ell = 0

private lemma pair_difference_data {T : ℝ} (hT : 0 < T)
    (Jv : U →ₗᵢ[ℝ] X) (Js : V →ₗᵢ[ℝ] Y) (Lv : AU →ₗᵢ[ℝ] A) (Ls : BU →ₗᵢ[ℝ] B)
    (jv : X →L[ℝ] A) (jvU : U →L[ℝ] AU) (js : Y →L[ℝ] B) (jsU : V →L[ℝ] BU)
    (mv fv : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (ms es : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (mv2 : Icc (0 : ℝ) T → A →L[ℝ] A →L[ℝ] ℝ)
    (ms2 : Icc (0 : ℝ) T → B →L[ℝ] B →L[ℝ] ℝ)
    (Pv : C(Icc (0 : ℝ) T, A)) (PvU : C(Icc (0 : ℝ) T, AU))
    (Ps : C(Icc (0 : ℝ) T, B)) (PsU : C(Icc (0 : ℝ) T, BU))
    (Vv : ℝ → X) (Uv : ℝ → U) (Vs : ℝ → Y) (Us : ℝ → V)
    (uv : A) (uvU : AU) (us : B) (usU : BU)
    (hv : differenceData hT Jv Lv jv jvU mv fv mv2 Pv PvU Vv Uv uv uvU)
    (hs : differenceData hT Js Ls js jsU ms (fun t => -es t) ms2 Ps PsU Vs Us us usU) :
    pairedData hT Jv Js Lv Ls jv jvU js jsU mv fv ms es mv2 ms2
      Pv PvU Ps PsU Vv Uv Vs Us uv uvU us usU := by
  unfold pairedData
  intro ν pt iv is mass flux dv ds d
  obtain ⟨wv, hvm, hvf, hvi, hvt, hv0, hvU0, hvPQ, hvUPQ, _hvzero⟩ := hv
  obtain ⟨ws, hsm, hsf, hsi, hst, hs0, hsU0, hsPQ, hsUPQ, _hszero⟩ := hs
  obtain ⟨w, hwi, hwt, hm, hf⟩ := paired_relative_forms Jv Js
    (fun t => mv (pt t)) (fun t => fv (pt t)) (fun t => ms (pt t)) (fun t => es (pt t))
    dv ds wv ws hvm hvf hsm hsf
  have hi (y : X × Y) : w.initial y =
      ⟪uv - Lv uvU, jv (Jv (Jv.toContinuousLinearMap.adjoint y.1))⟫_ℝ +
        ⟪us - Ls usU, js (Js (Js.toContinuousLinearMap.adjoint y.2))⟫_ℝ := by
    rw [hwi, hvi, hsi]
  refine ⟨w, hm, hf, hi, ?_, hv0, hvU0, hs0, hsU0, hvPQ, hvUPQ, hsPQ, hsUPQ, ?_, ?_⟩
  · intro t a b
    rw [hwt t t.property, ← hvt, ← hst]
  · intro hzero
    apply ContinuousLinearMap.ext
    intro y
    rw [hi, hzero.1, hzero.2, add_zero]
    rfl
  · intro Z hZ hrel Eₑ hEi hcross η hη hηc hηs hηn Cₑ ell hCi hClim hsec
    exact relative_pair_chain hT Jv Js (fun t => mass (pt t)) (fun t => flux (pt t))
      d w hm hf Z hZ hrel Eₑ hEi hcross η hη hηc hηs hηn Cₑ ell hCi hClim hsec

end NativeDifferenceData


private abbrev nativeChainStatement {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (U : TopologicalSpace.Opens M) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let mv := vectorMetricFamilyMass q g hb hA
    let fv := vectorMetricFamilyFlux q g hb hA hR
    let ms := scalarMetricFamilyMass q g hb
    let es := scalarMetricFamilyEnergy q g hb
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ A : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ B : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, B.val x = extendOpenTangentField U A.val x) ∧
          Lv (compactTangentTensorEquiv qU A) = (compactTangentTensorEquiv q B : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
      ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
          ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
            ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
                  ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
                      ∀ uv uvU us usU,
                        let dv := fun t => Qv uv t - Jv (QvU uvU t)
                        let ds := fun t => Qs us t - Js (QsU usU t)
                        let d : ℝ → X := fun t => (dv t, ds t)
                        ∃ w : timeH1 (X →L[ℝ] ℝ) T,
                          (∀ᵐ t ∂ν, ∀ a b,
                            w.toFun t (Jv a, Js b) = mass (pt t) (d t) (Jv a, Js b)) ∧
                          (∀ᵐ t ∂ν, ∀ a b,
                            w.deriv t (Jv a, Js b) = flux (pt t) (d t) (Jv a, Js b)) ∧
                          (∀ y, w.initial y =
                            ⟪uv - Lv uvU, jv (Jv (Jv.toContinuousLinearMap.adjoint y.1))⟫_ℝ +
                              ⟪us - Ls usU, js (Js (Js.toContinuousLinearMap.adjoint y.2))⟫_ℝ) ∧
                          (∀ (t : Icc (0 : ℝ) T) a b, w.toFun t (Jv a, Js b) =
                            vectorL2FamilyMass q g hb t ((Pv uv) t - Lv ((PvU uvU) t)) (jv (Jv a)) +
                              scalarL2MetricFamilyMass q g hb t
                                ((Ps us) t - Ls ((PsU usU) t)) (js (Js b))) ∧
                          (Pv uv) ⟨0, le_rfl, hT.le⟩ = uv ∧
                          (PvU uvU) ⟨0, le_rfl, hT.le⟩ = uvU ∧
                          (Ps us) ⟨0, le_rfl, hT.le⟩ = us ∧
                          (PsU usU) ⟨0, le_rfl, hT.le⟩ = usU ∧
                          (fun t => (Pv uv) (pt t)) =ᵐ[ν] (fun t => jv (Qv uv t)) ∧
                          (fun t => (PvU uvU) (pt t)) =ᵐ[ν] (fun t => jvU (QvU uvU t)) ∧
                          (fun t => (Ps us) (pt t)) =ᵐ[ν] (fun t => js (Qs us t)) ∧
                          (fun t => (PsU usU) (pt t)) =ᵐ[ν] (fun t => jsU (QsU usU t)) ∧
                          (((∀ a, ⟪uv - Lv uvU, jv (Jv a)⟫_ℝ = 0) ∧
                            (∀ b, ⟪us - Ls usU, js (Js b)⟫_ℝ = 0)) → w.initial = 0) ∧
                          ∀ (W : ℝ → X), MemLp W 2 volume →
                            (∀ᵐ t ∂volume, ∃ a b, (Jv a, Js b) = W t) →
                            ∀ (Eₑ : ℝ → ℝ), Integrable Eₑ volume →
                            (fun t => mass (pt t) (d t) (W t)) =ᵐ[ν] Eₑ →
                            ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
                              tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
                              ∀ (Cₑ : ℝ → ℝ → ℝ) (ell : ℝ),
                                (∀ᶠ h : ℝ in 𝓝[≠] 0,
                                  Integrable (fun t => η t * Cₑ h t) volume) →
                                Tendsto (fun h : ℝ => ∫ t, η t * Cₑ h t)
                                  (𝓝[≠] 0) (𝓝 ell) →
                                (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ),
                                  t ∈ tsupport η →
                                    2 * mass (pt t) (d t)
                                      ((Icc (0 : ℝ) T).indicator W (t + h) -
                                        (Icc (0 : ℝ) T).indicator W t) ≤
                                      Eₑ (t + h) - Eₑ t + h * Cₑ h t) →
                                Integrable (fun t => _root_.deriv η t * Eₑ t) ν ∧
                                Integrable (fun t => η t * flux (pt t) (d t) (W t)) ν ∧
                                (∫ t, _root_.deriv η t * Eₑ t ∂ν) +
                                  2 * (∫ t, η t * flux (pt t) (d t) (W t) ∂ν) + ell = 0

private lemma native_pair_chain
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    nativeChainStatement S hT hb hA hR U := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  unfold nativeChainStatement
  intro _σ q qU g ν pt X iv is mv fv ms es mass flux jv jvU js jsU Jv Js Ls
  obtain ⟨Lv, hLv, hjv, Pv, Qv, PvU, QvU, hv⟩ :=
    exists_native_nested_vector_evolution S hS hT hKR hKS hreg hb hA hR hSc U
  obtain ⟨Ps, Qs, PsU, QsU, hs⟩ :=
    exists_native_nested_scalar_evolution S hS hT hKS hreg hb hSc U
  refine ⟨Lv, hLv, hjv, Pv, Qv, PvU, QvU, Ps, Qs, PsU, QsU, ?_⟩
  intro uv uvU us usU
  exact pair_difference_data hT Jv Js Lv Ls jv jvU js jsU mv fv ms es
    (vectorL2FamilyMass q g hb) (scalarL2MetricFamilyMass q g hb)
    (Pv uv) (PvU uvU) (Ps us) (PsU usU)
    (fun t => Qv uv t) (fun t => QvU uvU t) (fun t => Qs us t) (fun t => QsU usU t)
    uv uvU us usU (hv uv uvU) (hs us usU)

/-- The actual coupled nested difference admits the relative signed chain rule. -/
theorem exists_native_nested_pair_chain_rule
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let mv := vectorMetricFamilyMass q g hb hA
    let fv := vectorMetricFamilyFlux q g hb hA hR
    let ms := scalarMetricFamilyMass q g hb
    let es := scalarMetricFamilyEnergy q g hb
    let mass := fun t => (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let flux := fun t => (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    let jv := TensorH1ComplToTensorL2 q 1 0
    let jvU := TensorH1ComplToTensorL2 qU 1 0
    let js := scalarH1ToL2 q
    let jsU := scalarH1ToL2 qU
    let Jv := vectorOpenH1Isometry q U
    let Js := scalarOpenH1Isometry q U
    let Ls := scalarOpenL2Isometry q U
    ∃ Lv : TensorL2 1 0 qU →ₗᵢ[ℝ] TensorL2 1 0 q,
      (∀ A : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ B : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, B.val x = extendOpenTangentField U A.val x) ∧
          Lv (compactTangentTensorEquiv qU A) = (compactTangentTensorEquiv q B : TensorL2 1 0 q)) ∧
      (∀ z, jv (Jv z) = Lv (jvU z)) ∧
      ∃ Pv : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
        ∃ Qv : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
          ∃ PvU : TensorL2 1 0 qU →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 qU),
            ∃ QvU : TensorL2 1 0 qU →L[ℝ] timeL2 (TensorH1Compl qU 1 0) T,
              ∃ Ps : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                  C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
                ∃ Qs : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
                    timeL2 (TensorH1Compl q 0 0) T,
                  ∃ PsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                      C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
                    ∃ QsU : Lp ℝ 2 (riemannianVolumeMeasure I U qU) →L[ℝ]
                        timeL2 (TensorH1Compl qU 0 0) T,
                      ∀ uv uvU us usU,
                        let dv := fun t => Qv uv t - Jv (QvU uvU t)
                        let ds := fun t => Qs us t - Js (QsU usU t)
                        let d : ℝ → X := fun t => (dv t, ds t)
                        ∃ w : timeH1 (X →L[ℝ] ℝ) T,
                          (∀ᵐ t ∂ν, ∀ a b,
                            w.toFun t (Jv a, Js b) = mass (pt t) (d t) (Jv a, Js b)) ∧
                          (∀ᵐ t ∂ν, ∀ a b,
                            w.deriv t (Jv a, Js b) = flux (pt t) (d t) (Jv a, Js b)) ∧
                          (∀ y, w.initial y =
                            ⟪uv - Lv uvU, jv (Jv (Jv.toContinuousLinearMap.adjoint y.1))⟫_ℝ +
                              ⟪us - Ls usU, js (Js (Js.toContinuousLinearMap.adjoint y.2))⟫_ℝ) ∧
                          (∀ (t : Icc (0 : ℝ) T) a b, w.toFun t (Jv a, Js b) =
                            vectorL2FamilyMass q g hb t ((Pv uv) t - Lv ((PvU uvU) t)) (jv (Jv a)) +
                              scalarL2MetricFamilyMass q g hb t
                                ((Ps us) t - Ls ((PsU usU) t)) (js (Js b))) ∧
                          (Pv uv) ⟨0, le_rfl, hT.le⟩ = uv ∧
                          (PvU uvU) ⟨0, le_rfl, hT.le⟩ = uvU ∧
                          (Ps us) ⟨0, le_rfl, hT.le⟩ = us ∧
                          (PsU usU) ⟨0, le_rfl, hT.le⟩ = usU ∧
                          (fun t => (Pv uv) (pt t)) =ᵐ[ν] (fun t => jv (Qv uv t)) ∧
                          (fun t => (PvU uvU) (pt t)) =ᵐ[ν] (fun t => jvU (QvU uvU t)) ∧
                          (fun t => (Ps us) (pt t)) =ᵐ[ν] (fun t => js (Qs us t)) ∧
                          (fun t => (PsU usU) (pt t)) =ᵐ[ν] (fun t => jsU (QsU usU t)) ∧
                          (((∀ a, ⟪uv - Lv uvU, jv (Jv a)⟫_ℝ = 0) ∧
                            (∀ b, ⟪us - Ls usU, js (Js b)⟫_ℝ = 0)) → w.initial = 0) ∧
                          ∀ (W : ℝ → X), MemLp W 2 volume →
                            (∀ᵐ t ∂volume, ∃ a b, (Jv a, Js b) = W t) →
                            ∀ (Eₑ : ℝ → ℝ), Integrable Eₑ volume →
                            (fun t => mass (pt t) (d t) (W t)) =ᵐ[ν] Eₑ →
                            ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
                              tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
                              ∀ (Cₑ : ℝ → ℝ → ℝ) (ell : ℝ),
                                (∀ᶠ h : ℝ in 𝓝[≠] 0,
                                  Integrable (fun t => η t * Cₑ h t) volume) →
                                Tendsto (fun h : ℝ => ∫ t, η t * Cₑ h t)
                                  (𝓝[≠] 0) (𝓝 ell) →
                                (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ),
                                  t ∈ tsupport η →
                                    2 * mass (pt t) (d t)
                                      ((Icc (0 : ℝ) T).indicator W (t + h) -
                                        (Icc (0 : ℝ) T).indicator W t) ≤
                                      Eₑ (t + h) - Eₑ t + h * Cₑ h t) →
                                Integrable (fun t => _root_.deriv η t * Eₑ t) ν ∧
                                Integrable (fun t => η t * flux (pt t) (d t) (W t)) ν ∧
                                (∫ t, _root_.deriv η t * Eₑ t ∂ν) +
                                  2 * (∫ t, η t * flux (pt t) (d t) (W t) ∂ν) + ell = 0
 := by
  have h := native_pair_chain (I := I) (M := M) (D := D) S hS
    (c := c) (T := T) (C := C) (B := B) (KR := KR) (KS := KS)
    hT hKR hKS hreg hb hA hR hSc U
  dsimp only [nativeChainStatement] at h
  dsimp only
  exact h

end DifferentialGeometry.PDE.RicciFlow
