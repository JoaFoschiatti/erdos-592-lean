import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s54 : Sector := tomaSector% "datos/U-s54.sec"
private theorem s54f0 : s54.bien maestro := by decide +kernel
private theorem s54f1 : s54.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s54f2 : s54.busca maestro s54.grupo.t.a s54.grupo.d.a s54.grupo.a := by decide +kernel
private theorem s54f3 : s54.busca maestro s54.grupo.t.b s54.grupo.d.b s54.grupo.l := by decide +kernel
private theorem s54f4 : s54.busca maestro s54.grupo.t.c s54.grupo.d.c s54.grupo.c := by decide +kernel
private theorem s54f5 : enlaza maestro s54.grupo.t s54.grupo.d 1 s54.grupo.u := by decide +kernel
private theorem s54f6 : enlaza maestro s54.grupo.t s54.grupo.d 2 s54.grupo.v := by decide +kernel
private theorem s54f7 : enlaza maestro s54.grupo.t s54.grupo.d 3 s54.grupo.w := by decide +kernel
private theorem s54f8 : exporta maestro s54.grupo.k s54.grupo.t s54.grupo.p := by decide +kernel

private theorem control54 : Completa maestro s54 :=
  ⟨s54f0,s54f1,s54f2,s54f3,s54f4,s54f5,s54f6,s54f7,s54f8⟩

noncomputable def bloque54 : Lote := ⟨s54.grupo.k,s54.grupo.p⟩
theorem valida54 : Lote.vale maestro bloque54 := control54.serie
#print axioms valida54

end Particion592.Nucleo.Superior
