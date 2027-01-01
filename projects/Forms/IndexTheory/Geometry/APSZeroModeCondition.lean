import IndexTheory.Hodge.CollarGluingPlus

/-! # The complete nonpositive spectral cut for the L² APS kernel -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4


namespace IdElongation
omit [T2Space U] [SigmaCompactSpace U] in
/-- The L² restriction of the negative APS kernel excludes exactly the nonpositive boundary
modes, including the zero eigenspace. -/
theorem mem_kerAPSMinusL2_iff_nonpositiveModes (S : IdElongation C g') (f : S.kerAPSMinus) :
    f ∈ S.kerAPSMinusL2 ↔ ∀ i, evenSigEigenvalue h oY i ≤ 0 →
      Tendsto (S.toIso.nE (f : TupU) i) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (S.toIso.nO (f : TupU) i) (𝓝[<] 0) (𝓝 0) := by
  have hs : -(S.ε/2) ∈ Ioo (-(3*S.toIso.ε/4)) 0 :=
    ⟨by change -(3*S.ε/4) < -(S.ε/2); linarith [S.ε_pos], by linarith [S.ε_pos]⟩
  rw [S.mem_kerAPSMinusL2_iff]
  constructor
  · intro hf i hi
    rcases hi.eq_or_lt with hi | hi
    · obtain ⟨he,ho⟩ := hf i hi
      have hev := Ioo_mem_nhdsLT (by linarith [S.toIso.ε_pos] : -(3*S.toIso.ε/4) < 0)
      have heq : S.toIso.nE (f : TupU) i =ᶠ[𝓝[<] 0] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with t ht
        rw [(S.toIso.neckCoef_exp f.property.1 (S.toIso_dirac f.property.2.1) i hs ht).1,he,zero_mul]
      have hoq : S.toIso.nO (f : TupU) i =ᶠ[𝓝[<] 0] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with t ht
        rw [(S.toIso.neckCoef_exp f.property.1 (S.toIso_dirac f.property.2.1) i hs ht).2,ho,zero_mul]
      exact ⟨tendsto_const_nhds.congr' heq.symm,tendsto_const_nhds.congr' hoq.symm⟩
    · exact f.property.2.2 i hi
  · intro hf i hi
    exact S.toIso.neckCoef_eq_zero f.property.1 (S.toIso_dirac f.property.2.1) i (hf i hi.le) hs

end IdElongation
end IndexTheory
end
