import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s14 : Sector := tomaSector% "datos/U-s14.sec"
private theorem s14f0 : s14.bien maestro := by decide +kernel
private theorem s14f1 : s14.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s14f2 : s14.busca maestro s14.grupo.t.a s14.grupo.d.a s14.grupo.a := by decide +kernel
private theorem s14f3 : s14.busca maestro s14.grupo.t.b s14.grupo.d.b s14.grupo.l := by decide +kernel
private theorem s14f4 : s14.busca maestro s14.grupo.t.c s14.grupo.d.c s14.grupo.c := by decide +kernel
private theorem s14f5 : enlaza maestro s14.grupo.t s14.grupo.d 1 s14.grupo.u := by decide +kernel
private theorem s14f6 : enlaza maestro s14.grupo.t s14.grupo.d 2 s14.grupo.v := by decide +kernel
private theorem s14f7 : enlaza maestro s14.grupo.t s14.grupo.d 3 s14.grupo.w := by decide +kernel
private theorem s14f8 : exporta maestro s14.grupo.k s14.grupo.t s14.grupo.p := by decide +kernel

private theorem control14 : Completa maestro s14 :=
  ⟨s14f0,s14f1,s14f2,s14f3,s14f4,s14f5,s14f6,s14f7,s14f8⟩

noncomputable def bloque14 : Lote := ⟨s14.grupo.k,s14.grupo.p⟩
theorem valida14 : Lote.vale maestro bloque14 := control14.serie
#print axioms valida14

end Particion592.Nucleo.Superior
