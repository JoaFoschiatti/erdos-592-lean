import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg38extra : Nat := tomaNumero% "datos/P5-38.extra"
noncomputable def pg38M : Mundo := presenta baseL 38 pg38extra

private noncomputable def pg38G : Grupo := tomaGrupo% "datos/P5-38.serie"
private theorem pg38Gf0 : pg38G.t.bien pg38M.n pg38M.w := by decide +kernel
private theorem pg38Gf1 : buscar pg38M pg38G.b pg38G.mascara pg38G.t.a pg38G.d.a pg38G.a := by decide +kernel
private theorem pg38Gf2 : buscar pg38M pg38G.b pg38G.mascara pg38G.t.b pg38G.d.b pg38G.l := by decide +kernel
private theorem pg38Gf3 : buscar pg38M pg38G.b pg38G.mascara pg38G.t.c pg38G.d.c pg38G.c := by decide +kernel
private theorem pg38Gf4 : enlaza pg38M pg38G.t pg38G.d 1 pg38G.u := by decide +kernel
private theorem pg38Gf5 : enlaza pg38M pg38G.t pg38G.d 2 pg38G.v := by decide +kernel
private theorem pg38Gf6 : enlaza pg38M pg38G.t pg38G.d 3 pg38G.w := by decide +kernel
private theorem reglaspg38G : Reglas pg38M pg38G :=
  ⟨pg38Gf0,pg38Gf1,pg38Gf2,pg38Gf3,pg38Gf4,pg38Gf5,pg38Gf6⟩

private noncomputable def pg38F : Placa := tomaPlaca% "datos/P5-38.placa"
private theorem pg38Ff0 : pg38F.normal := by decide +kernel
private theorem pg38Ff1 : sinLetras pg38F.n pg38F.nodos := by decide +kernel
private theorem pg38Ff2 : pg38F.giros := by decide +kernel
private theorem pg38Ff3 : seguidas pg38F.m pg38F.nodos pg38F.cola pg38F.reforzar := by decide +kernel
private theorem pg38Ff4 : presenteEn pg38F.n pg38F.nodos pg38F.pago pg38F.acierto := by decide +kernel
private theorem pg38Ff5 : presenteEn pg38F.n pg38F.nodos pg38F.falta pg38F.fallo := by decide +kernel
private theorem pg38Ff6 : buscar pg38M pg38G.b pg38G.mascara pg38F.idiomas pg38F.destinos pg38F.busqueda := by decide +kernel
private theorem pg38Ff7 : saltos pg38M pg38F.n pg38F.nodos pg38F.falta pg38F.idiomas pg38F.destinos := by decide +kernel
private theorem pg38Ff8 : bordes pg38M.n pg38F.n pg38G.t pg38F.nodos pg38F.pago pg38F.cola := by decide +kernel
private theorem pg38Ff9 : pg38F.publica := by decide +kernel
private theorem listapg38F : Lista pg38M pg38G pg38F :=
  ⟨pg38Ff0,pg38Ff1,pg38Ff2,pg38Ff3,pg38Ff4,pg38Ff5,pg38Ff6,pg38Ff7,pg38Ff8,pg38Ff9⟩

private noncomputable def pg38T : TablaProducto := tomaProducto% "datos/P5-38.prod"
private theorem pg38Tf0 : pg38M.w=28 := by decide +kernel
private theorem pg38Tf1 : acaba pg38M.n pg38T.t := by decide +kernel
private theorem pg38Tf2 : registro pg38M.m pg38T.inicio.cant pg38T.t pg38T.inicio.datos := by decide +kernel
private theorem pg38Tf3 : indica pg38M.m pg38T.lista pg38T.inicio.control := by decide +kernel
private theorem pg38Tf4 : carga pg38M.m pg38T.lista pg38T.t pg38T.v pg38T.completar := by decide +kernel
private theorem pg38Tf5 : buscar pg38M pg38T.b pg38T.mascara pg38T.t.a pg38T.d.x pg38T.da := by decide +kernel
private theorem pg38Tf6 : buscar pg38M pg38T.b pg38T.mascara pg38T.t.b pg38T.d.y pg38T.db := by decide +kernel
private theorem pg38Tf7 : enLetra pg38M pg38T.t pg38T.d 1 pg38T.uno := by decide +kernel
private theorem pg38Tf8 : enLetra pg38M pg38T.t pg38T.d 2 pg38T.dos := by decide +kernel
private theorem pg38Tf9 : enLetra pg38M pg38T.t pg38T.d 3 pg38T.tres := by decide +kernel
private theorem pg38Tf10 : porTres pg38M pg38T.t pg38T.v pg38T.d pg38T.separador := by decide +kernel
private theorem prodpg38T : Probada pg38M pg38T :=
  ⟨pg38Tf0,pg38Tf1,pg38Tf2,pg38Tf3,pg38Tf4,pg38Tf5,pg38Tf6,pg38Tf7,pg38Tf8,pg38Tf9,pg38Tf10⟩

private noncomputable def pg38Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-38-0.ped"
private theorem okpg38Y0 : pg38Y0.todas
    (Testigo.ver columnas pg38F.carta pg38T.inicio sinGiros) := by decide +kernel

private noncomputable def pg38Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-38-1.ped"
private theorem okpg38Y1 : pg38Y1.todas
    (Testigo.ver columnas pg38F.carta pg38T.inicio sinGiros) := by decide +kernel

private noncomputable def pg38Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-38-2.ped"
private theorem okpg38Y2 : pg38Y2.todas
    (Testigo.ver columnas pg38F.carta pg38T.inicio sinGiros) := by decide +kernel

private noncomputable def pg38Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-38-3.ped"
private theorem okpg38Y3 : pg38Y3.todas
    (Testigo.ver columnas pg38F.carta pg38T.inicio sinGiros) := by decide +kernel

noncomputable def pg38Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg38Y0) (bancoP pg38Y1)) (Coleccion.rama (bancoP pg38Y2) (bancoP pg38Y3)))

theorem pg38Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg38M A 38) :
    Acredita (Excepcion A columnas) pg38Banco := by
  have a := listapg38F.menu reglaspg38G (M:=A) h
  have u := prodpg38T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg38Y0) (aceptaP z a u (no_gira _) okpg38Y1)) (acreditar (aceptaP z a u (no_gira _) okpg38Y2) (aceptaP z a u (no_gira _) okpg38Y3)))

#print axioms pg38Verificado

end Particion592.Nucleo.Caso5
