import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s62 : Sector := tomaSector% "datos/U-s62.sec"
private theorem s62f0 : s62.bien maestro := by decide +kernel
private theorem s62f1 : s62.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s62f2 : s62.busca maestro s62.grupo.t.a s62.grupo.d.a s62.grupo.a := by decide +kernel
private theorem s62f3 : s62.busca maestro s62.grupo.t.b s62.grupo.d.b s62.grupo.l := by decide +kernel
private theorem s62f4 : s62.busca maestro s62.grupo.t.c s62.grupo.d.c s62.grupo.c := by decide +kernel
private theorem s62f5 : enlaza maestro s62.grupo.t s62.grupo.d 1 s62.grupo.u := by decide +kernel
private theorem s62f6 : enlaza maestro s62.grupo.t s62.grupo.d 2 s62.grupo.v := by decide +kernel
private theorem s62f7 : enlaza maestro s62.grupo.t s62.grupo.d 3 s62.grupo.w := by decide +kernel
private theorem s62f8 : exporta maestro s62.grupo.k s62.grupo.t s62.grupo.p := by decide +kernel

private theorem control62 : Completa maestro s62 :=
  ⟨s62f0,s62f1,s62f2,s62f3,s62f4,s62f5,s62f6,s62f7,s62f8⟩

noncomputable def bloque62 : Lote := ⟨s62.grupo.k,s62.grupo.p⟩
theorem valida62 : Lote.vale maestro bloque62 := control62.serie
#print axioms valida62

end Particion592.Nucleo.Superior
