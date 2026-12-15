import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s9 : Sector := tomaSector% "datos/U-s9.sec"
private theorem s9f0 : s9.bien maestro := by decide +kernel
private theorem s9f1 : s9.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s9f2 : s9.busca maestro s9.grupo.t.a s9.grupo.d.a s9.grupo.a := by decide +kernel
private theorem s9f3 : s9.busca maestro s9.grupo.t.b s9.grupo.d.b s9.grupo.l := by decide +kernel
private theorem s9f4 : s9.busca maestro s9.grupo.t.c s9.grupo.d.c s9.grupo.c := by decide +kernel
private theorem s9f5 : enlaza maestro s9.grupo.t s9.grupo.d 1 s9.grupo.u := by decide +kernel
private theorem s9f6 : enlaza maestro s9.grupo.t s9.grupo.d 2 s9.grupo.v := by decide +kernel
private theorem s9f7 : enlaza maestro s9.grupo.t s9.grupo.d 3 s9.grupo.w := by decide +kernel
private theorem s9f8 : exporta maestro s9.grupo.k s9.grupo.t s9.grupo.p := by decide +kernel

private theorem control9 : Completa maestro s9 :=
  ⟨s9f0,s9f1,s9f2,s9f3,s9f4,s9f5,s9f6,s9f7,s9f8⟩

noncomputable def bloque9 : Lote := ⟨s9.grupo.k,s9.grupo.p⟩
theorem valida9 : Lote.vale maestro bloque9 := control9.serie
#print axioms valida9

end Particion592.Nucleo.Superior
