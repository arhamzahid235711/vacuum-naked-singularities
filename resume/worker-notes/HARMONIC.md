# Harmonic reduction implementation plan

Began 2026-12-27 15:46 UTC in /workspace/publication-global. This plan is not a checked theorem. See PDE.md for the proved quasilinear system.

## Symmetric first-order realization

Choose a redundant set of constant spatial directions d, namely the three e_i plus e_i±e_j for all ordered i,j in Fin 3. Repetitions and zero directions are harmless. For any symmetric C near I put D=C−I, λ_{e_i}=1/2, λ²_{ij,±}=1/16 ± D_ij/4. The positive square roots are smooth locally. The exact identity Σ λ² d⊗d=C follows by grouping the two signs, giving (e_i⊗e_i+e_j⊗e_j)/8 + D_ij(e_i⊗e_j+e_j⊗e_i)/2 for each ordered pair. Diagonal contributions plus the three axes supply I. This avoids matrix square roots or differentiating a Cholesky inverse.

For q_tt = 2 B^i ∂i q_t + C^{ij} ∂i∂j q + F(q,∂q), set v=q_t and W_d=λ_d ∂d q. Unknown q may be a finite vector. Recover ∂i q directly as 2W_{e_i}. Use the system q_t=v, W_{d,t}=λ_d ∂d v + Dλ_d[v] W_d/λ_d, and v_t=2B^i∂i v+Σ λ_d ∂d W_d+F−Σ Dλ_d[W_d/λ_d] W_d. Genuine consistency is a homogeneous scalar ODE for W_d−λ_d ∂d q. Principal matrices symmetric, speed ≤1 at C=I,B=0 by Cauchy and the direction identity, ≤2 on a smaller ball by Signal.close. Quadratic equations with lower order sources may use this realization. Linear waves on a fixed background can use the same symbol and the variable-coefficient LinearPatch.


## Harmonic metric

Spacetime index none is time and some i is spatial. q stores 16 entries, use g=η+(q+qᵀ)/2 and h=g⁻¹. B^i=−h^{0i}/h^{00}, C^{ij}=−h^{ij}/h^{00}. First-kind Γ with output first. H_i=Σ h^{kl}Γ_{ikl}. Choose reduction Ric_{ij} = (∂i H_j + ∂j H_i)/2 with ordinary derivatives. The wave source before dividing by h^{00} is
2Σ h^{kl} h^{ab}(Γ_{a j l} Γ_{b i k}−Γ_{a k l} Γ_{b i j}) − Σ [(∂i h^{kl})Γ_{j k l}+(∂j h^{kl})Γ_{i k l}].
The principal part follows by commuting mixed derivatives in 2Σ h^{kl}(∂k Γ_{l i j}−∂j Γ_{l i k}). Symmetrizing the source is valid by geometric Ricci symmetry. Need explicit tetrad and connection linkage to Vacuum.Geometry.Lorentz.

At t=0 use unit lapse, zero shift, g_ij=D.g, v_ij=−2D.K. Then Γ_{0ij}=Kij and Γ_{i0j}=−Kij. Set v00=2 tr K and v0i=Σ h^{jk}Γ_{ijk}. Thus H=0 identically on that face, giving spatial Ricci components Ric_ij=0 there by the reduction. The momentum and Hamiltonian constraints ensure Ric_0i=0 and Ric_00=0 by the spacelike projection of curvature. The reduction then gives ∂t H_i=0. Twice contracting Bianchi and using the reduced equation yields
Σ h^{ab}(∇a Ric_bc+∇b Ric_ac−∇c Ric_ab)=0,
hence Σ h^{ab}∂a∂b H_c = 2 Σ h^{ab} Γ^p_ab Ric_pc. This is a homogeneous linear wave system for H with first-order source. Apply LinearPatch and the signal bound.


## 15:53 UTC. Actual reduction to symmetric systems checked

./repair-check.sh SecondOrder Beams, 13 new modules, 151 cumulative modules, 14,231 lines. SHA c2724173496a5e692e2272bba601a76c9bd89ca6dd61b2e8abc99d1b42896837 for logs/Repair/through-SecondOrder.SHA256, 43e8770737a44b3c0e538c141ce89d893437fb422ff802ba0f13db5c8b601e88 for through-SecondOrder-from-Beams.log. Key results standard axioms.

Namespace Vacuum.Repair.Hyper. Model ι has B, C and F. Background Q is exactly flat principal symbol and zero source at zero with smoothness and symmetry locally. Background.band_with produces a positive closed state ball of a genuine symmetric Wave.Law with speed ≤2 and any additional prescribed open condition. First-order components are q, rate, and weighted rays. The exact direction decomposition avoids differentiating matrix inverses. Development.recovered_gradient checks propagation of auxiliary spatial gradients by differentiating W/λ along t and proving ∂t(W/λ−∂d q)=0. Development.solution gives C∞ solutions of the original quasilinear wave operator with the same speed and regularity on the entire cylinder, assuming a solved first-order PDE and consistency only on the initial ball. Preparing initial fields, quantitative estimates, harmonic application and gauge remain.


## 16:01 UTC. Uniform Cauchy theorem and linear propagation verified

./repair-check.sh WaveCauchy LinearWave. 161 cumulative modules, 15,034 lines. SHA 27719695c014293c97a6e79b6b8baa6cf9faeaea509ac1e0188f30ebaf148a27 for logs/Repair/through-WaveCauchy.SHA256, 48bf5ef77b331f0f83920eb36bb87071e306e6ff09adb1f1134d37917598a931 for through-WaveCauchy-from-LinearWave.log. Key results standard axioms.

Hyper.wave_cauchy constructs smooth two-sided solutions for every sufficiently small smooth compact initial position/velocity pair to a quasilinear wave model with flat principal part and zero source at zero. No a priori bound or preexisting solution. For target m≥2, order m+6 Cartesian data yield uniform bounds to mixed order m+3 and Lipschitz dependence through m on any shorter cylinder whose backward speed-two cones fit inside the data. Band.cauchy lets the caller specify any additional open condition on the symbol before applying the same theorem. Hyper.Causal.unique covers the homogeneous linear first-order-coupled gauge wave on a given such background. The source and launch map in the metric case and propagation of the harmonic gauge remain separate work.


## 16:10 UTC. Exact Lorentz metric and twice-contracted Bianchi

./repair-check.sh PrincipalRicci Signature. 170 cumulative modules, 15,912 lines. SHA 784417e1c075ac64d23f621d5121d86d4a0a9d1d0829361c3e97bbb0521a6fa7 for logs/Repair/through-PrincipalRicci.SHA256 and ec42dc2794698f212d7c3da550a83f5e16fa5c9368f1154a5f4e91a9d3203976 for through-PrincipalRicci-from-Signature.log. Key results standard axioms. The 17-module dependency closure of Geometry.CovariantCurvature and Geometry.RepairLaunch from publication was separately copied and replayed with geometry.sh, source hashes in geometry/SHA256. Geometry sources are dependencies only, never part of Repair.

Namespace Vacuum.Repair.Einstein. signatures_near uses continuous indefinite Gram–Schmidt at the flat frame. harmonic_background and reduced_band construct the 16-component model from the actual Lorentz metric, its inverse, inverse differential and lowered Christoffel symbols. Reduced.M gives a smooth Geometry.Lorentz on the full cylinder. twice_bianchi proves the second contraction of the differential Bianchi identity for arbitrary C³ Geometry.Lorentz, derivative_bianchi includes all connection terms. curvature_formula and principal_trace identify the lower curvature convention and the principal reduced Ricci cancellation. The local chart is not yet asserted to be vacuum.


## 16:13 UTC. Gauge propagation and physical vacuum

./repair-check.sh GaugePropagation HarmonicConnection. 176 cumulative modules, 16,399 lines. SHA 3b9b2294d427c6abe9dd8950da1dbe3755f41e40fdecde520b9c35b31afee3cd for logs/Repair/through-GaugePropagation.SHA256 and bd8ac576279bda944a47179d82d007bdb084578b70af8ff9f081cc0a2b029fe9 for through-GaugePropagation-from-HarmonicConnection.log. Key results standard axioms.

Einstein.Reduced.ricci_identity checks the source against Geometry curvature. Averaging q and its transpose uses computed Ricci symmetry, never assumed symmetry preservation. Reduced.reduced_ricci proves the exact symmetric gradient equation. Reduced.gauge_box proves the stronger zeroth-order identity box H_c = 2 Σ g^{dl} Ric_dc H_l by tracing the upper connection. Reduced.gauge_zero and Reduced.vacuum prove gauge propagation and actual Geometry.Lorentz.IsVacuum on the two-sided open diamond |t|<T and ‖x−p‖+2|t|<R. GaugeZero so far requires initial gauge and its time derivative to vanish. Next prove those from spacelike constraints.


## 16:17 UTC. Both spacelike constraints imply vanishing gauge Cauchy data

./repair-check.sh GaugeInitial GaussianSlice. 182 cumulative modules, 16,879 lines. SHA 5bcde1064e857e004cfa4c86f572f873fec7eb9dc142afbc459b7f6fbf1b58fe for logs/Repair/through-GaugeInitial.SHA256 and 174d76efc27f7c9672c7ca453e832a1f3466c936eda28ea6a256834aa146862c for through-GaugeInitial-from-GaussianSlice.log. Key results standard axioms.

Slice.gauss and Slice.codazzi derive both projections from the initial metric, unit lapse, zero shift and ∂₀gᵢⱼ = −2Kᵢⱼ. The pointwise Gauss term uses fundamentalK j i k l, with the i,j flip removed only after contracting against symmetric inv i j. Thus Slice.hamiltonian and Slice.momentum yield the source constraints with their precise conventions. Reduced.gauge_initial and Reduced.vacuum_of_constraints require exactly the two initial harmonic derivatives of the lapse/shift metric entries and Data.VacuumAt throughout the ball, without assuming any normal derivative of gauge or vacuum.


## 16:23 UTC. Smooth spacelike Einstein construction and local stability

./repair-check.sh VacuumLaunch LaunchAlgebra. 189 cumulative modules, 17,553 lines. SHA 8ad49f62081362822b8b93e2e35d1611c84dedc9edb53d227a6c15d7924f2fbe for logs/Repair/through-VacuumLaunch.SHA256 and 87ce86f4c605f54ba8821fd54a92637b33450385df5f6220c684c207598938f6 for through-VacuumLaunch-from-LaunchAlgebra.log. New dependency Vacuum.Cap.Jet from publication, SHA fab725ea0ac936d21be4496a3203d94f51f3bd264baeb64c2a59b748aa56e040. Key results standard axioms.

Einstein.vacuum_cauchy is the spacelike vacuum existence theorem. For prescribed m≥2, 0≤τ<T, 0≤b, b+2τ<R, it returns δ,C>0 and a common data-to-chart map V. For every 0≤e≤δ and every data A smooth with all g−δ and K jets through m+7 bounded by e on ‖x‖≤5R/4, subject to Data.VacuumAt on ‖x‖<R, V A is a C∞ Geometry.Lorentz metric with IsVacuum, timelike t, vanishing harmonic covector and exact initial HarmonicSlice, with Cap.jet bounds through m+3 on the full open diamond. It additionally gives Lipschitz control through mixed order m on |t|≤τ, ‖x‖≤b in terms of local m+7 jets on ‖x‖<R. The compact preparation uses no smoothness outside the 5R/4 ball and no dependence estimate there. Launches will use m=k+8 and input k+15 as available from the k+14 spatial repair.


## 16:26 UTC. Raw punctured data to actual vacuum launches

./repair-check.sh UniformRepair DilationData. 194 cumulative modules, 17,919 lines. SHA 63df3e85b366b6be1de7fc9e9aa1353c2af63d73a48254fe1d4f0396e5885585 for logs/Repair/through-UniformRepair.SHA256 and b10d097183630ca5f61412cbc3cba5ab82727eb90f157c93c74849aaf13d4bae for through-UniformRepair-from-DilationData.log. Key results standard axioms. Geometry.RepairLaunch used directly from the independently replayed snapshot.

Einstein.spacelike_cauchy combines the full proof from Raw (n+6) with α,d∈(0,1), n≥2, B≥1. For n=308 and B=M it constructs constants C,K,ε₀>0 and common chart maps V,W for all ε≤ε₀, all L and every 0<a≤L/(4000B), producing smooth SpatialRepair 314 with the full weighted comparison and a Cluster 308. This contains core and every annular Geometry.Lorentz with IsVacuum on their entire respective open diamonds, Cap.jet bounds through 311, unit lapse and zero shift on the initial spacelike face, exact K and both gauge rates. Core and annular normalized coordinates are pack(t,x), underlying physical positions a • x and r • (x+p) respectively. Core retention through |t|≤20B, ‖x‖≤100B and shell retention through |t|≤1/100, ‖x‖≤1/8, for any a≤r<L/2 and unit p. Overlap compatibility is next.


## 16:35 UTC. Exact physical overlaps and Cauchy estimates for any independently selected charts

./repair-check.sh ScaleOverlap LocalCoefficient. SHA 3716abbfdf3da3ad5a5b07132c0aa75963c33bd5680fbd549f8e5c5aa2c7b131 for logs/Repair/through-ScaleOverlap.SHA256 and 9463899682755298e222e45f5004e6a9eeb80a7843e8999d88397be6d29d8e54 for through-ScaleOverlap-from-LocalCoefficient.log. ./repair-check.sh ShellCauchy ShellGap. 205 cumulative modules and 18,800 lines. SHA bd6d51c882f3cb18e0bc5825be4b604d6fa30cd8b259867b9abcf076e8a7f95b for through-ShellCauchy.SHA256 and 585c08aa1354a3f9bbb649aedd9a35920a4f0f072900aa670b0a8f356d17939c for through-ShellCauchy-from-ShellGap.log. Key results standard axioms.

Hyper.ClassicalWave.unique uses a Lipschitz bound on just the compact union of the two solution images on smaller cylinders. This allows arbitrary derivative size after dilation and needs no convexity assumption on admissible states. Einstein.Reduced.overlap winds the backward or forward cone through both cylinders and uses exact scaling of the harmonic equation and initial rates. Einstein.Realized.transition_eq and Realized.isometry compute the exact transition law at every point of a pairwise overlap, for arbitrary positive scales. No extra smallness or bound on scale ratios. Einstein.annular_comparison and fixed_annulus_cauchy use the weighted repairs of the same raw D and give retained Cⁿ estimates for any independently selected Realized charts. For two repairs at radii a and b sharing r≥4 max(a,b), the bound is K·(C₁(a/r)^d+C₂(b/r)^d).

