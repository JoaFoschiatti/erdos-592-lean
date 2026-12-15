import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s46 : Sector := tomaSector% "datos/U-s46.sec"
private theorem s46f0 : s46.bien maestro := by decide +kernel
private theorem s46f1 : s46.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s46f2 : s46.busca maestro s46.grupo.t.a s46.grupo.d.a s46.grupo.a := by decide +kernel
private theorem s46f3 : s46.busca maestro s46.grupo.t.b s46.grupo.d.b s46.grupo.l := by decide +kernel
private theorem s46f4 : s46.busca maestro s46.grupo.t.c s46.grupo.d.c s46.grupo.c := by decide +kernel
private theorem s46f5 : enlaza maestro s46.grupo.t s46.grupo.d 1 s46.grupo.u := by decide +kernel
private theorem s46f6 : enlaza maestro s46.grupo.t s46.grupo.d 2 s46.grupo.v := by decide +kernel
private theorem s46f7 : enlaza maestro s46.grupo.t s46.grupo.d 3 s46.grupo.w := by decide +kernel
private theorem s46f8 : exporta maestro s46.grupo.k s46.grupo.t s46.grupo.p := by decide +kernel

private theorem control46 : Completa maestro s46 :=
  ⟨s46f0,s46f1,s46f2,s46f3,s46f4,s46f5,s46f6,s46f7,s46f8⟩

noncomputable def bloque46 : Lote := ⟨s46.grupo.k,s46.grupo.p⟩
theorem valida46 : Lote.vale maestro bloque46 := control46.serie
#print axioms valida46

end Particion592.Nucleo.Superior
