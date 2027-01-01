/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowIntegration
import RicciFlow.Geometry.LieGroup.NilpotentCover
import RicciFlow.Geometry.LieGroup.InverseOrbitQuotient
import RicciFlow.Geometry.LieGroup.CoframeCoverNilpotent
import RicciFlow.Geometry.Metric.CoframeIsometry
import RicciFlow.Algebra.Lie.BilinearBracket
import RicciFlow.Algebra.Lie.NegBracketEquiv

/-! # The actual simply connected nilpotent cover of a small smooth coframe

The actual flow group, nilpotence criterion, simply connected integration and
left lattice quotient are constructed in sequence. The original positive
coefficient bracket and original coframe are retained by the exact negative
identity Lie equivalence. No norm on the integration model is substituted for
the original coefficient norm.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold DifferentialGeometry DifferentialGeometry.Analysis.ODE LieGroup
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : IsTopologicalGroup s.Group :=
  topologicalGroup_of_lieGroup s.model ∞
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) : LocallyCompactSpace s.Group :=
  s.coordinates.diffeomorph.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : LieAlgebra.OrderedIntegration L) (Γ : Subgroup s.Group) :
    ContMDiffConstSMul s.model ∞ Γ s.Group :=
  ⟨fun a => contMDiff_mul_left (I := s.model) (n := ∞) (a := (a : s.Group))⟩
variable {Q E F H M ι : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] [CompactSpace M]

/-- A complete small smooth Lie coframe on the original compact manifold
constructs a simply connected nilpotent covering group and its actual compact
left lattice quotient. The exact original coframe differential, basepoint,
covering action and quotient representative formula are retained. -/
theorem exists_nilpotent_cover_of_small_complete_coframe
    (B : E →L[ℝ] E →L[ℝ] E)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : Bundle.TotalSpace (F →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] E))))
    (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
        (omega y).toContinuousLinearMap)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (hcomplete : ∀ v : E, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
      IsMIntegralCurve γ (fun z => (omega z).symm v))
    (hsmall : ‖B‖ ≤ min (1 / 4096)
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ E) / 64))
    (hdiam : ∀ x y : M, riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega)
      x y ≤ ENNReal.ofReal 2) (p₀ : M) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    letI := B.lieAlgebraOfSkewJacobi hskew hjac
    ∃ s : LieAlgebra.OrderedIntegration E,
      Group.IsNilpotent s.Group ∧ SimplyConnectedSpace s.Group ∧
        ∃ p : s.Group → M, ContMDiff s.model I ∞ p ∧
          IsLocalDiffeomorph s.model I ∞ p ∧ p 1 = p₀ ∧
          (∀ x : s.Group, ∀ v : TangentSpace s.model x,
            omega (p x) (mfderiv s.model I p x v) =
              s.tangentEquiv.symm (maurerCartan (I := s.model) x v)) ∧
          ∃ Γ : Subgroup s.Group,
            IsQuotientCoveringMap p Γ ∧ DiscreteTopology Γ ∧
              ∃ hproper : ProperlyDiscontinuousSMul Γ s.Group,
                let _ := hproper
                CompactSpace (MulAction.orbitRel.Quotient Γ s.Group) ∧
                  ∃ e : MulAction.orbitRel.Quotient Γ s.Group ≃ₘ⟮s.model, I⟯ M,
                    ∀ x : s.Group, e (Quotient.mk (MulAction.orbitRel Γ s.Group) x) = p x := by
  classical
  let b := Module.finBasis ℝ E
  let hb := fun i => hcomplete (b i)
  let V := fun i y => (omega y).symm (b i)
  let hV := fun i => LocalCoframe.contMDiff_inverse_coframe_of_charts
    f hcover theta htheta omega hinverse hf (b i)
  let G := orderedFlowSubgroup V hV hb Finset.univ.toList
  obtain ⟨t, ht⟩ := LocalCoframe.exists_orderedFlow_coframe_lieGroup
    f hcover theta htheta omega hinverse hf B hMC b hb p₀
  let _ : TopologicalSpace G := t
  obtain ⟨c, hc⟩ := ht
  let _ : ChartedSpace E G := c
  obtain ⟨hLie, hrest⟩ := hc
  let _ := hLie
  obtain ⟨hT2, hconn, hcov, hlocal, hform, hbracket⟩ := hrest
  let _ := hT2
  let _ := hconn
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let omegaNeg := fun x => (omega x).trans negE.toContinuousLinearEquiv
  have hneg := contMDiff_coframe_postcomp omega homega negE.toContinuousLinearEquiv
  let p : G → M := fun g => ((g⁻¹ : G) : M ≃ₜ M) p₀
  let Γ := MulAction.stabilizer G p₀
  have hfiber (g : G) : g ∈ Γ ↔ p g = p 1 := by
    change g • p₀ = p₀ ↔ g⁻¹ • p₀ = (1 : G)⁻¹ • p₀
    rw [inv_one, one_smul, inv_smul_eq_iff]
    exact eq_comm
  have hcoeff (g : G) : (omegaNeg (p g)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, E) I p g) =
        (leftTranslateTangentEquiv (I := 𝓘(ℝ, E)) g).symm.toContinuousLinearMap := by
    ext w
    exact hform g w
  have hB : tangentBracket (I := 𝓘(ℝ, E)) (G := G) = -B := by
    ext u v
    exact hbracket u v
  have hnil := isNilpotent_of_bounded_coframe_cover p hlocal.contMDiff hcov
    omegaNeg hneg hcoeff Γ hfiber (by rw [hB, norm_neg]; exact hsmall) (by
      intro q
      rw [SmoothRiemannianMetric.ofCoframe_postcomp_linearIsometryEquiv omega homega negE]
      exact hdiam q (p 1))
  let _ : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ, E) G) := hnil.1
  obtain ⟨s₀, hs₀nil, hs₀sc, φ, hφ, hφlocal, hφsurj, _, hφdiff⟩ :=
    exists_simplyConnected_nilpotent_cover (I := 𝓘(ℝ, E)) (G := G)
  let _ := B.lieRingOfSkewJacobi hskew hjac
  let _ := B.lieAlgebraOfSkewJacobi hskew hjac
  let j₀ : E ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := LinearEquiv.refl ℝ E
  have hj₀ : ∀ u v, j₀ ⁅u, v⁆ = -⁅j₀ u, j₀ v⁆ := by
    intro u v
    change B u v = -⁅j₀ u, j₀ v⁆
    rw [hbracket, neg_neg]
    rfl
  let j : E ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G := j₀.toLieEquivOfNegBracket hj₀
  let s : LieAlgebra.OrderedIntegration E :=
    { s₀ with tangentEquiv := j.trans s₀.tangentEquiv }
  let P : s.Group → M := fun x => ((φ x)⁻¹ : G) • p₀
  have hPlocal : IsLocalDiffeomorph s.model I ∞ P := by
    intro x
    exact (hφlocal x).comp (K := I) (P := M) (hlocal (φ x))
  let _ : MulAction.IsPretransitive G M :=
    LocalCoframe.isPretransitive_orderedFlowSubgroup
      f hcover theta htheta omega hinverse hf B hMC b hb
  have hpsurj : Function.Surjective p := by
    intro y
    obtain ⟨g, hg⟩ := MulAction.IsPretransitive.exists_smul_eq (M := G) p₀ y
    refine ⟨g⁻¹, ?_⟩
    change (g⁻¹)⁻¹ • p₀ = y
    simpa only [inv_inv] using hg
  have hPsurj : Function.Surjective P := hpsurj.comp hφsurj
  have hjinv (w : GroupLieAlgebra 𝓘(ℝ, E) G) : j.symm w = -w := by
    have hj := j.apply_symm_apply w
    change -(j.symm w) = w at hj
    exact neg_eq_iff_eq_neg.mp hj
  have hPform (x : s.Group) (v : TangentSpace s.model x) :
      omega (P x) (mfderiv s.model I P x v) =
        s.tangentEquiv.symm (maurerCartan (I := s.model) x v) := by
    have hc := mfderiv_comp x
      (hlocal.contMDiff.mdifferentiableAt (x := φ x) (by simp))
      (hφ.mdifferentiableAt (x := x) (by simp))
    have hfneg := hform (φ x) (mfderiv s.model 𝓘(ℝ, E) φ x v)
    have hmc := maurerCartan_mfderiv_hom φ hφ x v
    rw [hφdiff] at hmc
    have hv : mfderiv s.model I P x v =
        mfderiv 𝓘(ℝ, E) I p (φ x) (mfderiv s.model 𝓘(ℝ, E) φ x v) :=
      congrArg (fun T : s₀.Model →L[ℝ] F => T v) hc
    have hneg : -omega (P x) (mfderiv s.model I P x v) =
        s₀.tangentEquiv.symm (maurerCartan (I := s.model) x v) :=
      (congrArg (fun w : F => -omega (P x) w) hv).trans (hfneg.trans hmc)
    change omega (P x) (mfderiv s.model I P x v) =
      j.symm (s₀.tangentEquiv.symm (maurerCartan (I := s.model) x v))
    exact (neg_eq_iff_eq_neg.mp hneg).trans (hjinv _).symm
  obtain ⟨hPcover, hdisc, hproper, hcompact, e, he⟩ :=
    exists_compact_quotient_of_inverse_orbit φ p₀ hPlocal hPsurj
  refine ⟨s, hs₀nil, hs₀sc, P, hPlocal.contMDiff, hPlocal, ?_, hPform,
    (MulAction.stabilizer G p₀).comap φ, hPcover, hdisc, hproper, hcompact, e, he⟩
  simp only [P, map_one, inv_one, one_smul]

end ContinuousLinearMap
