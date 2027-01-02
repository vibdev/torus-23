#set document(author:"Rusty", date:none, title:"A nondense orbit of ×2 and ×3 on the two-torus")
#let ink = rgb("#1b1b19")
#let muted = rgb("#52605d")
#let accent = rgb("#205e61")
#set page(paper:"a4", margin:(x: 23mm, top: 22mm, bottom: 18mm),
  header:context {
    let n = counter(page).get().first()
    if n > 1 {
      set text(size:9.5pt,fill:muted)
      [#emph[A nondense orbit of ×2 and ×3 on the two-torus] #h(1fr) #n]
    }
  })
#set text(font:"Libertinus Serif", lang:"en", size:11pt,fill:ink)
#set par(justify:true, leading:.63em,spacing:1.02em, linebreaks:"optimized")
#show regex("Lindenstrauss|Theorem"): set text(hyphenate:false)
#show link: set text(fill:accent)
#show math.equation.where(block:false): it => box(it)
#show math.equation: set text(size:10.55pt)
#show math.equation.where(block:true): set block(spacing:1.05em)
#show heading: set text(font:"Libertinus Serif",weight:"regular")
#show heading.where(level:1): set text(size:23pt)
#show heading.where(level:2): set text(size:16.5pt)
#show heading.where(level:2): set block(above:1.25em,below:.78em)
#let byline(it) = block(above:5pt,below:16pt)[#text(size:10pt,style:"italic",fill:muted,it)]
#let summary(it) = block(inset:(x:19pt),below:14pt)[
  #set text(hyphenate:false)
  #set par(leading:.67em)
  #smallcaps[Abstract.] #it]
#set table(stroke:none,inset:(x:4pt,y:5pt))
#show table: set table(stroke:(x,y)=> (top:if y==0 { .6pt + muted } else { none }, bottom: if y==6 { .6pt + muted } else { none }))
#let refentry(label,entry) = block(above:8pt,below:0pt)[
  #set text(size:10.9pt)
  #set par(justify:false,leading:.59em)
  #grid(columns:(40pt,1fr),text(fill:muted,label),entry)]
