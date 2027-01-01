/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectedPairing

/-! # Genuine smooth variational corrections commute with isometric pullback

The stationary equation is transported using actual geometric d, delta, Q and
Riemannian L2 pairings. The real scalar variance and torsion-absorption bounds
then invoke the proved uniqueness theorem to identify actual corrections.
No uniqueness, operator intertwining or correction equivariance is assumed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
  (hXY : ∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x))

include hmetric hXY in
/-- Actual isometric pullback transports stationarity against every genuine
smooth coefficient-mean-zero test form, in every positive degree. -/
theorem smooth_projected_stationary_pullback_iff {k : ℕ}
    (omega α : DifferentialForm I M (k + 1)) :
    (∀ β : smoothMeanZeroFrameForms g X hXframe hXorth (k + 1),
      frameProjectedPairing g X hXframe hXorth k
        (pullback Φ Φ.contMDiff omega + pullback Φ Φ.contMDiff α) β.val = 0) ↔
    (∀ β : smoothMeanZeroFrameForms g Y hYframe hYorth (k + 1),
      frameProjectedPairing g Y hYframe hYorth k (omega + α) β.val = 0) := by
  have hadd : pullback Φ Φ.contMDiff omega + pullback Φ Φ.contMDiff α =
      pullback Φ Φ.contMDiff (omega + α) := (pullbackLinearMap Φ Φ.contMDiff _).map_add .. |>.symm
  constructor
  · intro h β
    have hm := (mem_smoothMeanZeroFrameForms_pullback g X hXframe hXorth Y hYframe hYorth
      Φ hmetric hXY β.val).mpr β.property
    have he := h ⟨pullback Φ Φ.contMDiff β.val, hm⟩
    rw [hadd, frameProjectedPairing_pullback g X hXframe hXorth Y hYframe hYorth
      Φ hmetric hXY] at he
    exact he
  · intro h β
    obtain ⟨γ, hγ⟩ := (pullbackLinearEquiv Φ (k + 1)).surjective β.val
    have hγ' : pullback Φ Φ.contMDiff γ = β.val := hγ
    have hm : γ ∈ smoothMeanZeroFrameForms g Y hYframe hYorth (k + 1) := by
      apply (mem_smoothMeanZeroFrameForms_pullback g X hXframe hXorth Y hYframe hYorth
        Φ hmetric hXY γ).mp
      rw [hγ']
      exact β.property
    rw [hadd, ← hγ', frameProjectedPairing_pullback g X hXframe hXorth Y hYframe hYorth
      Φ hmetric hXY]
    exact h ⟨γ, hm⟩

include hmetric hXY in
/-- Under the actual scalar variance and small-torsion hypotheses giving
uniqueness, genuine smooth stationary corrections are identified by pullback.
The target correction need not have been constructed using a transported
connection: its genuine mean-zero and stationary properties suffice. -/
theorem pullback_smooth_projectedCorrection_eq [NeZero (Module.finrank ℝ E)]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    {k : ℕ}
    (hsmall : (9 * ((k + 1 : ℕ) : ℝ)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Fintype.card ι : ℝ)^(k + 4) +
        (Fintype.card ι : ℝ)^6)) * t^2 * P ≤ 1 / 2)
    (hprojection : (9 * (((k + 1 : ℕ) : ℝ) + 1)^2 *
      ((2 * ((k + 1 : ℕ) : ℝ) + 3) * (Fintype.card ι : ℝ)^(k + 5) +
        (Fintype.card ι : ℝ)^6)) * t^2 * (8 * (P + 1)) ≤ 1 / 2)
    (omega : DifferentialForm I M (k + 1))
    (α : smoothMeanZeroFrameForms g Y hYframe hYorth (k + 1))
    (hα : ∀ β : smoothMeanZeroFrameForms g Y hYframe hYorth (k + 1),
      frameProjectedPairing g Y hYframe hYorth k (omega + α.val) β.val = 0)
    (α' : smoothMeanZeroFrameForms g X hXframe hXorth (k + 1))
    (hα' : ∀ β : smoothMeanZeroFrameForms g X hXframe hXorth (k + 1),
      frameProjectedPairing g X hXframe hXorth k
        (pullback Φ Φ.contMDiff omega + α'.val) β.val = 0) :
    pullback Φ Φ.contMDiff α.val = α'.val := by
  have hm := (mem_smoothMeanZeroFrameForms_pullback g X hXframe hXorth Y hYframe hYorth
    Φ hmetric hXY α.val).mpr α.property
  let a : smoothMeanZeroFrameForms g X hXframe hXorth (k + 1) :=
    ⟨pullback Φ Φ.contMDiff α.val, hm⟩
  have ha := (smooth_projected_stationary_pullback_iff g X Y hXframe hXorth hYframe hYorth
    Φ hmetric hXY omega α.val).mpr hα
  obtain ⟨c, _, hc⟩ := existsUnique_smooth_projectedCorrection g D X hXframe hXorth hD ht hT
    P b hP0 hP hsmall hprojection (pullback Φ Φ.contMDiff omega)
  have hca : a = c := hc a ha
  have hca' : α' = c := hc α' hα'
  exact congrArg Subtype.val (hca.trans hca'.symm)

end DifferentialGeometry.Geometry.Hodge.Frame
