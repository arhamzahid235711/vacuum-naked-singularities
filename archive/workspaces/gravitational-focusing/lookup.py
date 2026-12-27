import urllib.request, urllib.parse, sys, json, pathlib
for arg in sys.argv[1:]:
    cat,term=arg.split(':',1)
    try: r=urllib.request.urlopen("https://api.github.com/search/"+cat+"?"+urllib.parse.urlencode({"q":term,"per_page":40}),timeout=20)
    except Exception as e: print(e); continue
    print(arg,r.status,r.headers.get('X-RateLimit-Remaining'))
    j=json.load(r)
    p=pathlib.Path('lookup')/(arg.replace('/','#')+'.json')
    p.write_text(json.dumps(j))
    print(j.get('total_count'))
    for i in j.get('items',[])[:16]:
        print(i.get('full_name',i.get('html_url')),str(i.get('title',i.get('description',i.get('commit',{}).get('message'))))[:240])
