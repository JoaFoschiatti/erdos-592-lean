import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s8 : Sector := tomaSector% "datos/U-s8.sec"
private theorem s8f0 : s8.bien maestro := by decide +kernel
private theorem s8f1 : s8.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s8f2 : s8.busca maestro s8.grupo.t.a s8.grupo.d.a s8.grupo.a := by decide +kernel
private theorem s8f3 : s8.busca maestro s8.grupo.t.b s8.grupo.d.b s8.grupo.l := by decide +kernel
private theorem s8f4 : s8.busca maestro s8.grupo.t.c s8.grupo.d.c s8.grupo.c := by decide +kernel
private theorem s8f5 : enlaza maestro s8.grupo.t s8.grupo.d 1 s8.grupo.u := by decide +kernel
private theorem s8f6 : enlaza maestro s8.grupo.t s8.grupo.d 2 s8.grupo.v := by decide +kernel
private theorem s8f7 : enlaza maestro s8.grupo.t s8.grupo.d 3 s8.grupo.w := by decide +kernel
private theorem s8f8 : exporta maestro s8.grupo.k s8.grupo.t s8.grupo.p := by decide +kernel

private theorem control8 : Completa maestro s8 :=
  ⟨s8f0,s8f1,s8f2,s8f3,s8f4,s8f5,s8f6,s8f7,s8f8⟩

noncomputable def bloque8 : Lote := ⟨s8.grupo.k,s8.grupo.p⟩
theorem valida8 : Lote.vale maestro bloque8 := control8.serie
#print axioms valida8

end Particion592.Nucleo.Superior
