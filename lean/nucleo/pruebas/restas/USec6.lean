import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s6 : Sector := tomaSector% "datos/U-s6.sec"
private theorem s6f0 : s6.bien maestro := by decide +kernel
private theorem s6f1 : s6.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s6f2 : s6.busca maestro s6.grupo.t.a s6.grupo.d.a s6.grupo.a := by decide +kernel
private theorem s6f3 : s6.busca maestro s6.grupo.t.b s6.grupo.d.b s6.grupo.l := by decide +kernel
private theorem s6f4 : s6.busca maestro s6.grupo.t.c s6.grupo.d.c s6.grupo.c := by decide +kernel
private theorem s6f5 : enlaza maestro s6.grupo.t s6.grupo.d 1 s6.grupo.u := by decide +kernel
private theorem s6f6 : enlaza maestro s6.grupo.t s6.grupo.d 2 s6.grupo.v := by decide +kernel
private theorem s6f7 : enlaza maestro s6.grupo.t s6.grupo.d 3 s6.grupo.w := by decide +kernel
private theorem s6f8 : exporta maestro s6.grupo.k s6.grupo.t s6.grupo.p := by decide +kernel

private theorem control6 : Completa maestro s6 :=
  ⟨s6f0,s6f1,s6f2,s6f3,s6f4,s6f5,s6f6,s6f7,s6f8⟩

noncomputable def bloque6 : Lote := ⟨s6.grupo.k,s6.grupo.p⟩
theorem valida6 : Lote.vale maestro bloque6 := control6.serie
#print axioms valida6

end Particion592.Nucleo.Superior
