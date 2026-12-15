import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s63 : Sector := tomaSector% "datos/U-s63.sec"
private theorem s63f0 : s63.bien maestro := by decide +kernel
private theorem s63f1 : s63.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s63f2 : s63.busca maestro s63.grupo.t.a s63.grupo.d.a s63.grupo.a := by decide +kernel
private theorem s63f3 : s63.busca maestro s63.grupo.t.b s63.grupo.d.b s63.grupo.l := by decide +kernel
private theorem s63f4 : s63.busca maestro s63.grupo.t.c s63.grupo.d.c s63.grupo.c := by decide +kernel
private theorem s63f5 : enlaza maestro s63.grupo.t s63.grupo.d 1 s63.grupo.u := by decide +kernel
private theorem s63f6 : enlaza maestro s63.grupo.t s63.grupo.d 2 s63.grupo.v := by decide +kernel
private theorem s63f7 : enlaza maestro s63.grupo.t s63.grupo.d 3 s63.grupo.w := by decide +kernel
private theorem s63f8 : exporta maestro s63.grupo.k s63.grupo.t s63.grupo.p := by decide +kernel

private theorem control63 : Completa maestro s63 :=
  ⟨s63f0,s63f1,s63f2,s63f3,s63f4,s63f5,s63f6,s63f7,s63f8⟩

noncomputable def bloque63 : Lote := ⟨s63.grupo.k,s63.grupo.p⟩
theorem valida63 : Lote.vale maestro bloque63 := control63.serie
#print axioms valida63

end Particion592.Nucleo.Superior
