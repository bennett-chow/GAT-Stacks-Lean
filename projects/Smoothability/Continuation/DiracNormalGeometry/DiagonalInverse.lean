import Smoothability.Topology.DiagonalTube

/-! Actual joint exponential and logarithm branches on a uniform compact diagonal tube. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- A jointly smooth inverse of the actual exponential pair, with an explicit closed-disk
margin, original exponential-domain control, and the actual basepoint and center laws.
Both inverse identities and openness are carried by the same partial homeomorphism. -/
theorem exists_diagonalExponential_inverse :
    ∃ ρ > 0, ∃ Φ : OpenPartialHomeomorph (TangentBundle I M) (M × M),
      Φ.source = {p | ‖p.2‖ < 8 * ρ} ∧
      (∀ p, Φ p = (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2)) ∧
      ContMDiffOn I.tangent (I.prod I) ∞ Φ Φ.source ∧
      ContMDiffOn (I.prod I) I.tangent ∞ Φ.symm Φ.target ∧
      (∀ x, (x, x) ∈ Φ.target) ∧
      (∀ p ∈ Φ.source, p.2 ∈ TauCeti.Manifold.expDomain I M p.proj) ∧
      (∀ p : TangentBundle I M, ‖p.2‖ ≤ 4 * ρ → p ∈ Φ.source) ∧
      (∀ q ∈ Φ.target, (Φ.symm q).proj = q.1) ∧
      (∀ q ∈ Φ.target,
        TauCeti.Manifold.riemannianExp I M (Φ.symm q).proj (Φ.symm q).2 = q.2) ∧
      (∀ q ∈ Φ.target,
        (Φ.symm q).2 ∈ TauCeti.Manifold.expDomain I M (Φ.symm q).proj) ∧
      ∀ x, Φ.symm (x, x) = zeroSection E (TangentSpace I) x := by
  obtain ⟨r, hr, Ψ, hsource, hforward, hdiag, hdomain⟩ :=
    exists_partialDiffeomorph_diagonalExponential (I := I) (M := M)
  let Φ := Ψ.toOpenPartialHomeomorph
  have hs : Φ.source = {p | ‖p.2‖ < 8 * (r / 8)} := by
    change Ψ.source = {p | ‖p.2‖ < 8 * (r / 8)}
    simpa only [show (8 : ℝ) * (r / 8) = r by ring] using hsource
  have hf (p : TangentBundle I M) :
      Φ p = (p.proj, TauCeti.Manifold.riemannianExp I M p.proj p.2) := hforward p
  have hd (p : TangentBundle I M) (hp : p ∈ Φ.source) :
      p.2 ∈ TauCeti.Manifold.expDomain I M p.proj := hdomain p hp
  refine ⟨r / 8, div_pos hr (by norm_num), Φ, hs, hf,
    Ψ.contMDiffOn_toFun, Ψ.contMDiffOn_invFun, hdiag, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hs]
    change ‖p.2‖ < 8 * (r / 8)
    linarith
  · intro q hq
    have h := Φ.right_inv hq
    rw [hf] at h
    exact congrArg Prod.fst h
  · intro q hq
    have h := Φ.right_inv hq
    rw [hf] at h
    exact congrArg Prod.snd h
  · intro q hq
    exact hd _ (Φ.map_target hq)
  · intro x
    have hz : zeroSection E (TangentSpace I) x ∈ Φ.source := by
      rw [hs]
      change ‖(0 : TangentSpace I x)‖ < 8 * (r / 8)
      rw [norm_zero]
      linarith
    have hfz : Φ (zeroSection E (TangentSpace I) x) = (x, x) := by
      rw [hf]
      exact Prod.ext rfl (TauCeti.Manifold.riemannianExp_zero x)
    rw [← hfz]
    exact Φ.left_inv hz

end Smoothability
