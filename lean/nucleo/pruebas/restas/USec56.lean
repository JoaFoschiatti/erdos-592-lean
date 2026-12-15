import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s56 : Sector := tomaSector% "datos/U-s56.sec"
private theorem s56f0 : s56.bien maestro := by decide +kernel
private theorem s56f1 : s56.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s56f2 : s56.busca maestro s56.grupo.t.a s56.grupo.d.a s56.grupo.a := by decide +kernel
private theorem s56f3 : s56.busca maestro s56.grupo.t.b s56.grupo.d.b s56.grupo.l := by decide +kernel
private theorem s56f4 : s56.busca maestro s56.grupo.t.c s56.grupo.d.c s56.grupo.c := by decide +kernel
private theorem s56f5 : enlaza maestro s56.grupo.t s56.grupo.d 1 s56.grupo.u := by decide +kernel
private theorem s56f6 : enlaza maestro s56.grupo.t s56.grupo.d 2 s56.grupo.v := by decide +kernel
private theorem s56f7 : enlaza maestro s56.grupo.t s56.grupo.d 3 s56.grupo.w := by decide +kernel
private theorem s56f8 : exporta maestro s56.grupo.k s56.grupo.t s56.grupo.p := by decide +kernel

private theorem control56 : Completa maestro s56 :=
  ⟨s56f0,s56f1,s56f2,s56f3,s56f4,s56f5,s56f6,s56f7,s56f8⟩

noncomputable def bloque56 : Lote := ⟨s56.grupo.k,s56.grupo.p⟩
theorem valida56 : Lote.vale maestro bloque56 := control56.serie
#print axioms valida56

end Particion592.Nucleo.Superior
